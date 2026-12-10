import csv
import requests
import os
import re
import html
import time
import json
import hashlib
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, replace
from browser_pool import browser_events
from pathlib import Path
from datetime import datetime, timedelta, timezone
from concurrent.futures import ThreadPoolExecutor
from monitor_io import (url_key, pdf_date, read_modified, recent_modified, paced_get,
                        prefetched, shared_browser, settle, paginate_browser, embedded_pdf_links, click_once, BrowserBudgetExceeded,
                        download_candidate, confirms_pdf, scroll_collect)
from io import BytesIO
from bs4 import BeautifulSoup
from lxml import html as lxml_html
from urllib.parse import parse_qsl, unquote, urlencode, urldefrag, urljoin, urlparse, urlsplit

# =========================
# RUN MODE CONFIGURATION
# =========================

RUN_MODE = os.environ.get("RUN_MODE", "full").strip().lower()
TARGET_URL_FILE = os.environ.get("TARGET_URL_FILE", "documents.csv").strip()
SOURCE_STRATEGY_FILE = os.environ.get("SOURCE_STRATEGY_FILE", "source_strategies_" + Path(TARGET_URL_FILE).stem + ".json")
try:
    source_strategies = json.loads(Path(SOURCE_STRATEGY_FILE).read_text())
except (OSError, ValueError):
    source_strategies = {}
browser_attempted_sources = set()
source_page_fingerprints = {}
DEFER_BROWSER = False
browser_jobs = {}
BROWSER_PROGRESS_CALLBACK = None
BROWSER_TITLE_CALLBACK = None

ENABLE_BROWSER_FALLBACK = os.environ.get("ENABLE_BROWSER_FALLBACK", "true").strip().lower() == "true"
# Seconds (at most 30% of the remaining browser time) the custom year-dropdown phase may use per page.
CUSTOM_DROPDOWN_SECONDS = float(os.environ.get("CUSTOM_DROPDOWN_SECONDS", "8"))
# Learning pass: open in the browser ONCE every source that has no saved strategy yet, then remember in
# source_strategies whether that page really needs the browser (hidden year dropdown, load more, JavaScript).
# Sources already learned are not opened again. OFF by default.
BROWSER_PROBE_UNKNOWN = os.environ.get("BROWSER_PROBE_UNKNOWN", "false").strip().lower() == "true"
# 0 = never repeat. Otherwise re-learn a source when its saved strategy is older than this many days
# (minimum 8, because a "browser not required" verdict is trusted for 7 days anyway).
_reprobe_days = float(os.environ.get("BROWSER_REPROBE_DAYS", "0") or 0)
BROWSER_REPROBE_DAYS = max(8.0, _reprobe_days) if _reprobe_days > 0 else 0.0
ENABLE_RAW_LINKS = os.environ.get("ENABLE_RAW_LINKS", "false").strip().lower() == "true"

# Sleep between URLs to reduce blocking
SLEEP_SECONDS = float(os.environ.get("SLEEP_SECONDS", "2"))

# Retry failed URLs once after the first pass
RETRY_FAILED_URLS = os.environ.get("RETRY_FAILED_URLS", "true").strip().lower() == "true"
RETRY_SLEEP_SECONDS = float(os.environ.get("RETRY_SLEEP_SECONDS", "10"))
# Add to diff.csv only if PDF Created/Modified metadata date is recent
ENABLE_PDF_METADATA_DIFF_FILTER = os.environ.get(
    "ENABLE_PDF_METADATA_DIFF_FILTER",
    "true"
).strip().lower() == "true"

PDF_METADATA_RECENCY_DAYS = int(os.environ.get("PDF_METADATA_RECENCY_DAYS", "60"))

# Avoid downloading extremely large files only for metadata
PDF_METADATA_MAX_BYTES = int(
    os.environ.get("PDF_METADATA_MAX_BYTES", str(100 * 1024 * 1024))
)
ENABLE_DIFF_DECISION_LOGS = os.environ.get(
    "ENABLE_DIFF_DECISION_LOGS",
    "true"
).strip().lower() == "true"
if RUN_MODE in ["full", "seed"]:
    OUTPUT_FILE = "output.csv"
    RAW_FILE = "raw_links.csv"
    ISSUES_FILE = "capture_issues.csv"
elif RUN_MODE == "test":
    OUTPUT_FILE = "output_test.csv"
    RAW_FILE = "raw_links_test.csv"
    ISSUES_FILE = "capture_issues_test.csv"
elif RUN_MODE == "baseline":
    OUTPUT_FILE = "output_baseline.csv"
    RAW_FILE = "raw_links_baseline.csv"
    ISSUES_FILE = "capture_issues_baseline.csv"
else:
    OUTPUT_FILE = "output.csv"
    RAW_FILE = "raw_links.csv"
    ISSUES_FILE = "capture_issues.csv"
OUTPUT_FILE = os.environ.get("OUTPUT_FILE", OUTPUT_FILE).strip()
RAW_FILE = os.environ.get("RAW_FILE", RAW_FILE).strip()
ISSUES_FILE = os.environ.get("ISSUES_FILE", ISSUES_FILE).strip()
DIFF_FILE = os.environ.get("DIFF_FILE", "diff.csv").strip()
KNOWN_DOCUMENTS_FILE = os.environ.get("KNOWN_DOCUMENTS_FILE", "known_documents.csv").strip()
REPORT_KEYWORDS_FILE = os.environ.get("REPORT_KEYWORDS_FILE", "report_keywords.csv").strip()
DOCUMENT_CANONICAL_FILE = os.environ.get(
    "DOCUMENT_CANONICAL_FILE",
    "document_canonical_keys.csv"
).strip()
URL_STATUS_FILE = os.environ.get("URL_STATUS_FILE", "url_status.csv").strip()
# Final clean summary file
RUN_SUMMARY_FILE = os.environ.get("RUN_SUMMARY_FILE", "run_summary_master.csv").strip()

# =========================
# LOCKED CSV FORMATS
# =========================

RUN_SUMMARY_FIELDNAMES = [
    "run_number",
    "date",
    "run_mode",
    "url_file",
    "total_urls_processed",
    "total_documents_captured",
    "new_diff_records",
    "issue_count",
    "success_zero_docs_count",
    "fetch_failed_status_count",
    "fetch_error_count",
    "browser_fallback_enabled",
    "output_file",
    "raw_file",
    "issues_file"
]

DIFF_FIELDNAMES = [
    "date",
    "company",
    "document_title",
    "document_url"
]

KNOWN_DOCUMENTS_FIELDNAMES = [
    "first_seen_date",
    "company",
    "document_title",
    "document_url",
    "source_run_mode"
]
URL_STATUS_FIELDNAMES = [
    "url",
    "last_working_date",
    "last_working_docs_count",
    "latest_status_code",
    "latest_issue",
    "url_file"
]
DOCUMENT_CANONICAL_FIELDNAMES = [
    "company",
    "canonical_document_key",
    "pdf_metadata_date"
]
output_data = []
raw_links = []

# Every PDF found on each source's page, INCLUDING PDFs that were skipped because another
# source already listed them (output.csv lists each PDF only once). Written only by the main
# process, only when LINK_DOCUMENTS_FILE is set; nothing else in the scraper reads it.
link_documents = []
LINK_DOCUMENTS_FILE = os.environ.get("LINK_DOCUMENTS_FILE", "").strip()


def record_link_document(source_url, title, document_url):
    if not LINK_DOCUMENTS_FILE or not source_url or not document_url:
        return
    link_documents.append({
        "source_url": source_url,
        "document_title": title or "Unknown Title",
        "document_url": document_url
    })


def save_link_documents():
    if not LINK_DOCUMENTS_FILE:
        return
    with open(LINK_DOCUMENTS_FILE, "w", newline="", encoding="utf-8") as link_documents_file:
        writer = csv.DictWriter(link_documents_file, fieldnames=["source_url", "document_title", "document_url"])
        writer.writeheader()
        writer.writerows(link_documents)
issue_rows = []
url_status_updates = {}

# Retry queue for failed/zero-doc URLs


class RetryQueue(list):
    """Retry list that remembers when each failed URL was queued."""

    def append(self, item):
        item = dict(item)
        item["queued_at"] = time.monotonic()
        super().append(item)


retry_queue = RetryQueue()

# Global duplicate prevention across the whole run
global_seen_document_urls = set()

# Known document history loaded from known_documents.csv
known_document_urls = set()
known_source_urls = set()
known_document_urls_before_run = set()
known_source_urls_before_run = set()
known_documents_to_append = []
document_canonical_keys = {}
document_canonical_keys_before_run = {}

current_date = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

# =========================
# REQUEST HEADERS / FETCH
# =========================

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                  "AppleWebKit/537.36 (KHTML, like Gecko) "
                  "Chrome/124.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Connection": "keep-alive"
}

IGNORE_WORDS = {
    "download",
    "view",
    "open",
    "read",
    "click",
    "file",
    "document",
    "pdf",
    "link",
    "here",
    "more",
    "details"
}

BAD_SECTION_TITLES = {
    "disclosures",
    "reports",
    "announcements",
    "investor relations",
    "financial reports",
    "company announcements",
    "corporate governance"
}

IMAGE_OR_ASSET_EXTENSIONS = (
    ".png",
    ".jpg",
    ".jpeg",
    ".svg",
    ".gif",
    ".webp",
    ".ico",
    ".css",
    ".js",
    ".woff",
    ".woff2",
    ".ttf",
    ".eot"
)


def fetch_url(source_url):
    """
    Safe fetch logic.

    Default:
    - Use old simple paced_get() behavior for all normal URLs.

    Special:
    - Use browser-like headers + retry only for EQT ESG site,
      because EQT was timing out with normal request.

    Extra:
    - If a normal site returns 403 / 406 / 429,
      retry once with browser-like headers.
      This helps intermittent blocking without changing behavior for normal 200 pages.
    """

    source_lower = source_url.lower()

    # Special handling only for EQT ESG site
    if "esg.eqt.com" in source_lower:
        try:
            response = paced_get(
                source_url,
                timeout=30,
                headers=HEADERS
            )
            return response

        except requests.exceptions.Timeout as e:
            print(f"EQT timeout while fetching {source_url}: {e}")
            print("Retrying EQT once with longer timeout...")

            try:
                response = paced_get(
                    source_url,
                    timeout=60,
                    headers=HEADERS
                )
                return response

            except Exception as retry_error:
                print(f"EQT retry failed: {retry_error}")
                return None

        except requests.exceptions.ConnectionError as e:
            print(f"EQT connection error while fetching {source_url}: {e}")
            return None

        except Exception as e:
            print(f"EQT request error while fetching {source_url}: {e}")
            return None

    # Default old behavior for all other websites
    try:
        response = paced_get(source_url, timeout=15)

        # Generic retry only when site blocks simple request
        if response.status_code in [403, 406, 429]:
            print(f"Status {response.status_code} detected. Retrying with browser-like headers...")

            try:
                parsed = urlparse(source_url)

                retry_headers = HEADERS.copy()
                retry_headers["Referer"] = f"{parsed.scheme}://{parsed.netloc}/"

                retry_response = paced_get(
                    source_url,
                    timeout=25,
                    headers=retry_headers
                )

                print("Retry status:", retry_response.status_code)

                return retry_response

            except Exception as retry_error:
                print(f"Blocked-status retry failed: {retry_error}")
                return response

        return response

    except requests.exceptions.Timeout as e:
        print(f"Timeout while fetching {source_url}: {e}")
        return None

    except requests.exceptions.ConnectionError as e:
        print(f"Connection error while fetching {source_url}: {e}")
        return None

    except Exception as e:
        print(f"Request error while fetching {source_url}: {e}")
        return None


def add_issue(source_url, issue_type, status_code="", documents_captured=0, error_message=""):
    issue_rows.append({
        "date": current_date,
        "run_mode": RUN_MODE,
        "url_file": TARGET_URL_FILE,
        "source_url": source_url,
        "issue_type": issue_type,
        "status_code": status_code,
        "documents_captured": documents_captured,
        "error_message": error_message
    })


def validate_csv_header(file_path, expected_fieldnames):
    """
    Lock CSV format.

    If the file already exists and its header does not exactly match
    the expected fieldnames, stop the run before corrupting the file.
    """

    if not os.path.exists(file_path):
        return

    try:
        with open(file_path, newline="", encoding="utf-8") as existing_file:
            reader = csv.reader(existing_file)
            existing_header = next(reader, None)

        if existing_header is None:
            return

        if existing_header != expected_fieldnames:
            raise ValueError(
                f"CSV header mismatch in {file_path}. "
                f"Expected: {expected_fieldnames}. "
                f"Found: {existing_header}. "
                f"Please backup/reset this file before running again."
            )

    except StopIteration:
        return


def load_known_documents():
    """
    Load permanent known document history.

    known_document_urls:
    - used to prevent old documents from appearing in diff again.

    known_source_urls:
    - used to identify newly onboarded source URLs.
    """

    loaded_document_urls = set()
    loaded_source_urls = set()

    if not os.path.exists(KNOWN_DOCUMENTS_FILE):
        return loaded_document_urls, loaded_source_urls

    validate_csv_header(KNOWN_DOCUMENTS_FILE, KNOWN_DOCUMENTS_FIELDNAMES)

    try:
        with open(KNOWN_DOCUMENTS_FILE, newline="", encoding="utf-8") as known_file:
            reader = csv.DictReader(known_file)

            for r in reader:
                document_url = r.get("document_url", "")
                company = r.get("company", "")

                if document_url:
                    loaded_document_urls.add(normalize_url_key(document_url))

                if company:
                    loaded_source_urls.add(normalize_url_key(company))


    except Exception as e:
        print(f"Known documents load error: {e}")

    return loaded_document_urls, loaded_source_urls


def append_known_documents():
    """
    Append new known documents to known_documents.csv.

    This runs only for seed/full modes.
    Test and baseline modes do not update permanent known history.
    """

    if RUN_MODE not in ["full", "seed"]:
        return

    if not known_documents_to_append:
        return

    validate_csv_header(KNOWN_DOCUMENTS_FILE, KNOWN_DOCUMENTS_FIELDNAMES)

    file_exists = os.path.exists(KNOWN_DOCUMENTS_FILE)

    for record in known_documents_to_append:
        extra_keys = set(record.keys()) - set(KNOWN_DOCUMENTS_FIELDNAMES)
        missing_keys = set(KNOWN_DOCUMENTS_FIELDNAMES) - set(record.keys())

        if extra_keys or missing_keys:
            raise ValueError(
                f"Known documents row format mismatch. "
                f"Extra keys: {extra_keys}. "
                f"Missing keys: {missing_keys}. "
                f"Record: {record}"
            )

    with open(KNOWN_DOCUMENTS_FILE, "a", newline="", encoding="utf-8") as known_file:
        writer = csv.DictWriter(known_file, fieldnames=KNOWN_DOCUMENTS_FIELDNAMES)

        if not file_exists:
            writer.writeheader()

        writer.writerows(known_documents_to_append)


def load_previous_output_by_company():
    """
    Load previous output.csv before current run overwrites it.

    Kept for compatibility, but current output preservation is intentionally disabled.
    """

    previous_output_by_company = {}

    if not os.path.exists(OUTPUT_FILE):
        return previous_output_by_company

    try:
        with open(OUTPUT_FILE, newline="", encoding="utf-8") as old_output_file:
            reader = csv.DictReader(old_output_file)

            for r in reader:
                company = r.get("company", "")
                document_url = r.get("document_url", "")

                if not company or not document_url:
                    continue

                previous_output_by_company.setdefault(company, []).append({
                    "company": company,
                    "document_title": r.get("document_title", "Unknown Title"),
                    "document_title_source": r.get("document_title_source", "previous_output"),
                    "document_url": document_url
                })

    except Exception as e:
        print(f"Previous output load error: {e}")

    return previous_output_by_company


def preserve_previous_output_documents(target_source_urls, previous_output_by_company):
    """
    Preserve previous output documents for target URLs.

    Function kept intentionally, but current system does not call it.
    output.csv represents only documents captured in current run.
    known_documents.csv is the permanent history used for diff protection.
    """

    preserved_count = 0

    for source_url in target_source_urls:
        previous_docs = previous_output_by_company.get(source_url, [])

        for doc in previous_docs:
            document_url = doc.get("document_url", "")

            if not document_url:
                continue

            if not mark_document_seen(document_url):
                continue

            preserved_doc = {
                "company": doc.get("company", source_url),
                "document_title": doc.get("document_title", "Unknown Title"),
                "document_title_source": doc.get("document_title_source", "previous_output_reused"),
                "document_url": document_url
            }

            output_data.append(preserved_doc)
            preserved_count += 1

    if preserved_count > 0:
        print(f"PREVIOUS OUTPUT PRESERVED → {preserved_count} documents")

    return preserved_count


def queue_known_document_if_new(doc):
    """
    Add document to known_documents queue if not already known.

    This is used in seed/full only.
    """

    if RUN_MODE not in ["full", "seed"]:
        return

    # Unknown dates/transient failures must be eligible for another attempt next run.
    key = normalize_url_key(doc.get("document_url", ""))
    if key in pdf_metadata_status and pdf_metadata_status[key] != "ok":
        return

    document_url = doc.get("document_url", "")

    if not document_url:
        return

    document_key = normalize_url_key(document_url)

    if document_key in known_document_urls:
        return

    known_document_urls.add(document_key)
    company_key = normalize_url_key(doc.get("company", ""))
    
    if company_key:
        known_source_urls.add(company_key)
        
        known_documents_to_append.append({
        "first_seen_date": current_date,
        "company": doc.get("company", ""),
        "document_title": doc.get("document_title", "Unknown Title"),
        "document_url": document_url,
        "source_run_mode": RUN_MODE
    })


def normalize_text(text):
    if not text:
        return ""

    text = html.unescape(text)
    text = unquote(text)
    text = re.sub(r"\s+", " ", text)
    return text.strip()

def log_diff_decision(document_title, document_url, source_url, decision, reason, extra=""):
    """
    Print clear reason why a captured document was added/skipped from diff.
    """

    if not ENABLE_DIFF_DECISION_LOGS:
        return

    print(
        f"DIFF DECISION → {decision} | "
        f"reason={reason} | "
        f"title={limit_document_title_words(document_title or 'Unknown Title', max_words=20)} | "
        f"source={source_url} | "
        f"doc={document_url}"
        + (f" | {extra}" if extra else "")
    )
def limit_document_title_words(title, max_words=20):
    """
    Limit document title to maximum 60 words.

    This prevents long page/filter/container text from becoming document_title.
    """

    title = normalize_text(title)

    if not title:
        return ""

    words = title.split()

    if len(words) <= max_words:
        return title

    return " ".join(words[:max_words])
def parse_pdf_metadata_date(raw_date):
    return pdf_date(raw_date)


pdf_metadata_date_cache = {}
pdf_metadata_status = {}


def get_pdf_metadata_date(document_url):
    key = normalize_url_key(document_url)
    if key not in pdf_metadata_date_cache:
        value, status = read_modified(document_url, HEADERS, PDF_METADATA_MAX_BYTES)
        pdf_metadata_date_cache[key] = value
        pdf_metadata_status[key] = status
        print(f"PDF PROPERTY → modified={value} status={status} | {document_url}")
    return pdf_metadata_date_cache[key]


def is_pdf_metadata_recent_for_diff(document_url, recency_days=60):
    return recent_modified(get_pdf_metadata_date(document_url), recency_days)


def load_report_keywords():
    """
    Load configurable report/card keywords from report_keywords.csv.

    If report_keywords.csv is missing or empty, use safe default keywords.
    This allows adding future card/report phrases without changing Python code.
    """

    default_keywords = [
        "integrated annual report",
        "annual report",
        "sustainability report",
        "esg report",
        "climate report",
        "cdp",
        "databook"
    ]

    keywords = []

    if os.path.exists(REPORT_KEYWORDS_FILE):
        try:
            with open(REPORT_KEYWORDS_FILE, newline="", encoding="utf-8") as keyword_file:
                reader = csv.DictReader(keyword_file)

                for row in reader:
                    keyword = normalize_text(row.get("keyword", ""))

                    if keyword:
                        keywords.append(keyword.lower())

        except Exception as e:
            print(f"Report keywords load error: {e}")

    if not keywords:
        keywords = default_keywords

    unique_keywords = []
    seen_keywords = set()

    for keyword in keywords:
        key = keyword.lower().strip()

        if key and key not in seen_keywords:
            seen_keywords.add(key)
            unique_keywords.append(key)

    return unique_keywords


def build_report_keyword_regex():
    """
    Build regex pattern from report_keywords.csv values.
    Spaces in keywords are converted to flexible whitespace.
    """

    escaped_keywords = []

    for keyword in REPORT_CARD_KEYWORDS:
        keyword = keyword.strip()

        if not keyword:
            continue

        escaped = re.escape(keyword)
        escaped = escaped.replace(r"\ ", r"\s+")
        escaped_keywords.append(escaped)

    if not escaped_keywords:
        escaped_keywords = [
            r"annual\s+report",
            r"sustainability\s+report",
            r"esg\s+report"
        ]

    return r"(" + "|".join(escaped_keywords) + r")"


REPORT_CARD_KEYWORDS = load_report_keywords()
REPORT_CARD_KEYWORD_REGEX = build_report_keyword_regex()


def is_generic_action_title(text):
    """
    Detect weak/generic link text that should not be used as document title.
    """

    text = normalize_text(text).lower()

    if not text:
        return True

    generic_patterns = [
        r"^download\s*(pdf|report|document|file)?",
        r"^view\s*(pdf|report|document|file)?",
        r"^open\s*(pdf|report|document|file)?",
        r"^read\s*(more|report|document)?",
        r"^click\s*here",
        r"^learn\s*more",
        r"opens?\s+in\s+(a\s+)?new\s+(window|tab)",
        r"^pdf$",
        r"^download$",
        r"^view$",
        r"^open$",
        r"^more$",
        r"^details$",
        r"^file$",
        r"^document$"
    ]

    return any(re.search(pattern, text, re.IGNORECASE) for pattern in generic_patterns)


def is_date_only(text):
    text = normalize_text(text)

    date_patterns = [
        r"^\d{1,2}\s+\w+,\s+\d{4}$",
        r"^\d{1,2}\s+\w+\s+\d{4}$",
        r"^\d{1,2}[/-]\d{1,2}[/-]\d{2,4}$",
        r"^\d{4}[/-]\d{1,2}[/-]\d{1,2}$"
    ]

    return any(re.match(pattern, text, re.IGNORECASE) for pattern in date_patterns)


def is_number_file(text):
    text = normalize_text(text).lower()

    text = text.replace(".pdf", "")
    text = text.replace(".ashx", "")
    text = text.replace("_", "-")

    return bool(re.match(r"^[0-9\-]+$", text))


def is_uuid_like(text):
    text = normalize_text(text).lower()
    text = text.replace(" ", "-")

    uuid_pattern = r"^[a-f0-9]{8}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{12}$"

    return bool(re.match(uuid_pattern, text))


def is_bad_title(text):
    text = normalize_text(text)
    lower = text.lower()

    if not text:
        return True

    if is_generic_action_title(text):
        return True

    if lower in IGNORE_WORDS:
        return True

    if lower in BAD_SECTION_TITLES:
        return True

    if len(text) < 6:
        return True

    if is_date_only(text):
        return True

    if is_number_file(text):
        return True

    if is_uuid_like(text):
        return True

    if lower in ["download pdf", "view pdf", "open pdf"]:
        return True

    if not re.search(r"[a-zA-Z]", text):
        return True

    return False


def is_image_or_asset_url(url):
    lower = url.lower().split("?")[0]
    return lower.endswith(IMAGE_OR_ASSET_EXTENSIONS)


def clean_title_from_url(url):
    parsed = urlparse(url)
    path = parsed.path

    parts = [p for p in path.split("/") if p]

    if not parts:
        return ""

    filename_raw = parts[-1]
    filename_raw = unquote(filename_raw)
    filename_raw = html.unescape(filename_raw)
    filename_raw = filename_raw.split("?")[0]

    filename_without_ext = filename_raw
    filename_without_ext = filename_without_ext.replace(".pdf", "")
    filename_without_ext = filename_without_ext.replace(".ashx", "")
    filename_without_ext = filename_without_ext.replace(".aspx", "")
    filename_without_ext = filename_without_ext.replace(".html", "")

    if is_uuid_like(filename_without_ext):
        return ""

    filename = filename_without_ext.replace("-", " ")
    filename = filename.replace("_", " ")
    filename = normalize_text(filename)

    if is_bad_title(filename):
        return ""

    return filename


def normalize_url_key(url):
    return url_key(url)

def canonical_document_key(url):
    """
    Build stable document identity for URLs where websites change cache/hash/download numbers.

    Examples handled:
    - /_09212b24e5fed151422edb1f6b2b6c4d/
    - report_356.pdf
    - report-356.pdf
    - query parameters like ?f=20260527100716 are already ignored
    """

    parsed = urlparse(url or "")
    path = parsed.path or ""

    # Normalize random hash folder like /_09212b24e5fed151422edb1f6b2b6c4d/
    path = re.sub(
        r"/_[a-f0-9]{12,}/",
        "/_ASSET_HASH/",
        path,
        flags=re.IGNORECASE
    )

    # Normalize trailing numeric version/download id before .pdf
    # Example: Business_356.pdf -> Business_NUM.pdf
    path = re.sub(
        r"([_-])\d{3,}(?=\.pdf$)",
        r"\1NUM",
        path,
        flags=re.IGNORECASE
    )

    return f"{parsed.scheme}://{parsed.netloc}{path}".lower()


def metadata_date_to_string(metadata_date):
    if not metadata_date:
        return ""

    try:
        return metadata_date.strftime("%Y-%m-%d")
    except Exception:
        return ""


def parse_canonical_metadata_date(raw_date):
    if not raw_date:
        return None

    raw_date = str(raw_date).strip()

    for fmt in ["%Y-%m-%d", "%Y-%m-%d %H:%M:%S"]:
        try:
            return datetime.strptime(raw_date, fmt)
        except Exception:
            pass

    return None


def load_document_canonical_keys():
    """
    Load canonical document identity file.

    File format:
    company,canonical_document_key,pdf_metadata_date
    """

    loaded = {}

    if not os.path.exists(DOCUMENT_CANONICAL_FILE):
        return loaded

    try:
        if os.path.getsize(DOCUMENT_CANONICAL_FILE) == 0:
            return loaded
    except Exception:
        pass

    try:
        validate_csv_header(DOCUMENT_CANONICAL_FILE, DOCUMENT_CANONICAL_FIELDNAMES)

        with open(DOCUMENT_CANONICAL_FILE, newline="", encoding="utf-8") as canonical_file:
            reader = csv.DictReader(canonical_file)

            for row in reader:
                company = row.get("company", "")
                canonical_key = row.get("canonical_document_key", "")

                if not company or not canonical_key:
                    continue

                company_key = normalize_url_key(company)
                loaded[(company_key, canonical_key)] = {
                    "company": company,
                    "canonical_document_key": canonical_key,
                    "pdf_metadata_date": row.get("pdf_metadata_date", "")
                }

    except Exception as e:
        print(f"Document canonical keys load error: {e}")

    return loaded


def queue_document_canonical_record(doc):
    """
    Store canonical key for captured PDF links.

    IMPORTANT:
    Do not download/read PDF metadata here.
    Metadata is expensive and should only be fetched during diff decision
    for true new document candidates.

    This function only uses metadata if it was already fetched and cached.
    """

    document_url = doc.get("document_url", "")
    company = doc.get("company", "")

    if not document_url or not company:
        return

    if ".pdf" not in document_url.lower():
        return

    company_key = normalize_url_key(company)
    canonical_key = canonical_document_key(document_url)

    if not company_key or not canonical_key:
        return

    document_key = normalize_url_key(document_url)

    metadata_date_string = ""

    # Use cached metadata only. Do NOT call get_pdf_metadata_date() here.
    if document_key in pdf_metadata_date_cache:
        metadata_date_string = metadata_date_to_string(
            pdf_metadata_date_cache.get(document_key)
        )

    key = (company_key, canonical_key)

    existing = document_canonical_keys.get(key)

    if not existing:
        document_canonical_keys[key] = {
            "company": company,
            "canonical_document_key": canonical_key,
            "pdf_metadata_date": metadata_date_string
        }
        return

    existing_date = parse_canonical_metadata_date(
        existing.get("pdf_metadata_date", "")
    )
    new_date = parse_canonical_metadata_date(metadata_date_string)

    # Update stored metadata only if current cached metadata is newer.
    if new_date and (not existing_date or new_date > existing_date):
        existing["pdf_metadata_date"] = metadata_date_string

    document_canonical_keys[key] = existing


def save_document_canonical_keys():
    """
    Save canonical document keys file.
    """

    rows = list(document_canonical_keys.values())

    rows.sort(
        key=lambda r: (
            r.get("company", ""),
            r.get("canonical_document_key", "")
        )
    )

    with open(DOCUMENT_CANONICAL_FILE, "w", newline="", encoding="utf-8") as canonical_file:
        writer = csv.DictWriter(
            canonical_file,
            fieldnames=DOCUMENT_CANONICAL_FIELDNAMES
        )
        writer.writeheader()
        writer.writerows(rows)

def record_url_status(source_url, status_code, documents_captured, latest_issue=""):
    """
    Record latest status for a source URL during this run.

    last_working_date is updated later only if documents_captured > 0.
    """

    if not source_url:
        return

    source_key = normalize_url_key(source_url)

    if documents_captured > 0:
        latest_issue = ""

    url_status_updates[source_key] = {
        "url": source_url,
        "latest_status_code": str(status_code),
        "latest_issue": latest_issue,
        "url_file": TARGET_URL_FILE,
        "_documents_captured": int(documents_captured or 0)
    }


def save_url_status_file():
    """
    Save URL status tracker.

    File format:
    url,last_working_date,last_working_docs_count,latest_status_code,latest_issue,url_file

    Logic:
    - latest_status_code/latest_issue are updated every run.
    - last_working_date/last_working_docs_count update only when docs_captured > 0.
    """

    existing_rows_by_key = {}

    if os.path.exists(URL_STATUS_FILE):
        try:
            validate_csv_header(URL_STATUS_FILE, URL_STATUS_FIELDNAMES)

            with open(URL_STATUS_FILE, newline="", encoding="utf-8") as status_file:
                reader = csv.DictReader(status_file)

                for row in reader:
                    url = row.get("url", "")

                    if not url:
                        continue

                    existing_rows_by_key[normalize_url_key(url)] = {
                        "url": url,
                        "last_working_date": row.get("last_working_date", ""),
                        "last_working_docs_count": row.get("last_working_docs_count", ""),
                        "latest_status_code": row.get("latest_status_code", ""),
                        "latest_issue": row.get("latest_issue", ""),
                        "url_file": row.get("url_file", "")
                    }

        except Exception as e:
            print(f"URL status load error: {e}")

    for source_key, update in url_status_updates.items():
        existing = existing_rows_by_key.get(source_key, {
            "url": update.get("url", ""),
            "last_working_date": "",
            "last_working_docs_count": "",
            "latest_status_code": "",
            "latest_issue": "",
            "url_file": update.get("url_file", TARGET_URL_FILE)
        })

        docs_captured = int(update.get("_documents_captured", 0))

        existing["url"] = update.get("url", existing.get("url", ""))
        existing["latest_status_code"] = update.get("latest_status_code", "")
        existing["latest_issue"] = update.get("latest_issue", "")
        existing["url_file"] = update.get("url_file", TARGET_URL_FILE)

        if docs_captured > 0:
            existing["last_working_date"] = current_date
            existing["last_working_docs_count"] = str(docs_captured)

        existing_rows_by_key[source_key] = existing

    final_rows = list(existing_rows_by_key.values())

    final_rows.sort(
        key=lambda r: (
            r.get("latest_status_code", ""),
            r.get("url_file", ""),
            r.get("url", "")
        )
    )

    with open(URL_STATUS_FILE, "w", newline="", encoding="utf-8") as status_file:
        writer = csv.DictWriter(status_file, fieldnames=URL_STATUS_FIELDNAMES)
        writer.writeheader()
        writer.writerows(final_rows)


def mark_document_seen(document_url):
    """
    Mark document URL globally.
    Returns True if this document URL is new for the current run.
    Returns False if duplicate.
    """

    duplicate_key = normalize_url_key(document_url)

    if duplicate_key in global_seen_document_urls:
        return False

    global_seen_document_urls.add(duplicate_key)
    return True


# Publisher-page document titles

WS = re.compile(r"\s+")
SIZE = r"\d+(?:[.,]\d+)?\s*(?:bytes?|[kmgt]i?b)"
FORMAT = re.compile(
    r"\s*(?:[\[(]\s*(?:PDF(?:\s*[,|/·-]\s*"
    + SIZE
    + r")?|"
    + SIZE
    + r")\s*[\])]|(?:\s+|\s*[|·]\s*)PDF)\s*$",
    re.I,
)
ACTION = re.compile(
    r"(?:click(?: here)?(?: to)?|download|view|open|read|access|get|full|print|digital|online|the|this|as|a|in|more|report|document|file|copy|now|version|pdf|html|icon|button|link|here|attachment|format|english|hindi|हिंदी|डाउनलोड)(?:\s+|$)",
    re.I,
)
YEAR = re.compile(
    r"(?:(?:FY|CY)\s*)?(?:19|20)\d\d(?:\s*[-–/‐]\s*(?:\d{2}|\d{4}))?\*?", re.I
)
META = re.compile(
    r"(?:"
    + SIZE
    + r"|\d+[\s./-]+\d+[\s./-]+\d+|\d+|\d+\s+(?:Jan\w*|Feb\w*|Mar\w*|Apr\w*|May|Jun\w*|Jul\w*|Aug\w*|Sep\w*|Oct\w*|Nov\w*|Dec\w*)\s+\d{2,4})",
    re.I,
)
TITLE_HEADER = re.compile(
    r"(?:document|report|publication|attachment)?\s*(?:title|name|description|subject)|document|report|particulars|subject",
    re.I,
)
HEADINGS = {"h1", "h2", "h3", "h4", "h5", "h6", "legend", "figcaption"}
BLOCKS = HEADINGS | {
    "p",
    "div",
    "br",
    "li",
    "section",
    "article",
    "td",
    "th",
    "tr",
    "dt",
    "dd",
}
FILE_ATTRS = (
    "href",
    "data-pdf",
    "data-pdf-url",
    "data-download-url",
    "data-file",
    "data-download",
    "data-src",
    "data-link",
    "data-href",
    "data-url",
    "src",
    "data",
)
CONTROL_QUERY = "//a[@href]|//area[@href]|//*[@data-pdf or @data-pdf-url or @data-download-url or @data-file or @data-download or @data-src or @data-link or @data-href or @data-url]|//*[@onclick]|//iframe[@src]|//embed[@src]|//object[@data]"
JS_LITERAL = re.compile(
    r"""(?:window\.open\s*\(\s*|(?:window\.)?location(?:\.href)?\s*=\s*)['"]([^'"]+)['"]""",
    re.I,
)
KNOWN_OTHER = re.compile(r"\.(?:xlsx?|docx?|pptx?|zip|jpg|png|csv|mp[34]|svg)$", re.I)


def compact(value):
    return WS.sub(" ", value or "").strip()


def visible(node):
    """Respect inline word boundaries. Treat layout tags as whitespace."""
    parts = []

    def walk(el):
        if not isinstance(el.tag, str) or el.tag in {
            "script",
            "style",
            "svg",
            "template",
            "noscript",
        }:
            return
        if el.get("aria-hidden", "").lower() == "true" or "hidden" in el.attrib:
            return
        if el.tag in BLOCKS:
            parts.append(" ")
        if el.tag == "input" and el.get("type", "").lower() in {"button", "submit"}:
            parts.append(el.get("value", ""))
        parts.append(el.text or "")
        for child in el:
            walk(child)
            parts.append(child.tail or "")
        if el.tag in BLOCKS:
            parts.append(" ")

    walk(node)
    return compact("".join(parts))


def label(raw):
    """Remove interface decorations, keeping meaningful punctuation and qualifiers."""
    s = compact(raw).strip("| \t")
    if re.fullmatch(r"(?:for (?:more|further) (?:details|information)[, ]+)?click here[.!]?", s, re.I):
        return ""
    s = re.sub(r"^view document\s+", "", s, flags=re.I)
    s = re.sub(r"\s+PDF\s*/\s*" + SIZE + r"\s*(?:Download|Herunterladen)?$", "", s, flags=re.I)
    s = re.sub(r"\s+(?:Download|Herunterladen)$", "", s, flags=re.I)
    s = re.sub(
        r"\s*\(?opens? in (?:a )?new (?:window|tab)\)?[.]?$", "", s, flags=re.I
    ).strip()
    s = re.sub(r"[,|]\s*(?:view|download|open) PDF$", "", s, flags=re.I).strip()
    s = re.sub(r"^PDF\s*[-:|]\s*", "", s, flags=re.I)
    while s != (clean := FORMAT.sub("", s)):
        s = clean.strip()
    s = re.sub(r"^download\s+(?:the\s+)?(?=.+)", "", s, flags=re.I)
    s = re.sub(r"\s*\(\s*\d+\s+pages?\s*\)\s*$", "", s, flags=re.I).strip()
    s = s.rstrip(":：").strip()
    if re.fullmatch(
        r"(?:PDF|Adobe|Acrobat|document|download|file|icon|image|opens|in|a|new|window|tab|[\W_])+",
        s,
        re.I,
    ):
        return ""
    words = compact(re.sub(r"[^\w]+", " ", s))
    if (
        not words
        or not any(c.isalpha() for c in s)
        or len(s) > 320
        or not ACTION.sub("", words).strip()
    ):
        return ""
    if (
        META.fullmatch(s)
        or YEAR.fullmatch(s)
        or re.search(r"\.pdf(?:[?#].*)?$", s, re.I)
        or re.match(r"^(?:https?://|www\.)", s, re.I)
    ):
        return ""
    return s


def pdf_target(el, base, known):
    for attr in FILE_ATTRS:
        value = (el.get(attr) or "").strip()
        if attr in {"src", "data"} and el.tag not in {"iframe", "embed", "object"}:
            continue
        if (
            not value
            or value.startswith("#")
            or value.lower().startswith("javascript:")
        ):
            continue
        try:
            published_url = urljoin(base, value)
            url = urldefrag(published_url)[0]
            u = urlsplit(url)
            if u.scheme not in ("http", "https") or not u.hostname:
                continue
        except ValueError:
            continue
        if url in known:
            return url, "caller_confirmed_pdf", published_url
        path = unquote(u.path)
        if path.lower().endswith(".pdf") or any(
            v.lower().endswith(".pdf")
            or (k.lower() in ("format", "type", "ext") and v.lower() == "pdf")
            for k, v in parse_qsl(u.query)
        ):
            return url, "pdf_url", published_url
        if KNOWN_OTHER.search(path):
            continue
        if (
            el.get("type", "").lower() == "application/pdf"
            or attr in {"data-pdf", "data-pdf-url"}
            or el.get("download", "").lower().endswith(".pdf")
        ):
            return url, "publisher_pdf_hint", published_url
        icons = [
            src.split("?", 1)[0].rsplit("/", 1)[-1] for src in el.xpath(".//img/@src")
        ]
        hints = " ".join(
            [
                visible(el),
                el.get("aria-label", ""),
                el.get("title", ""),
                *el.xpath(".//img/@alt"),
                *icons,
            ]
        )
        if re.search(r"\bpdf\b", hints, re.I) and not re.search(
            r"\.html?$", path, re.I
        ):
            return url, "publisher_pdf_hint", published_url
        download_path = re.search(
            r"(?:^|/)(?:downloads?|getfile|attachment|file)(?:[./]|$)", path, re.I
        )
        if (
            attr == "data-download-url"
            or "download" in el.attrib
            or (
                download_path
                and visible(el).lower() in {"download", "download now", "download file"}
            )
        ):
            return url, "unverified_download", published_url
    m = JS_LITERAL.search(el.get("onclick", "") or el.get("href", ""))
    if m and not m.group(1).lower().startswith("javascript:"):
        raw = m.group(1)
        proxy = lxml_html.Element("a", href=raw)
        return pdf_target(proxy, base, known)
    return None


@dataclass
class Document:
    page_url: str
    pdf_url: str
    title: str = ""
    status: str = "review"
    title_source: str = "no_local_title"
    evidence: str = ""
    evidence_xpath: str = ""
    row_context: str = ""
    column_context: str = ""
    link_basis: str = ""
    occurrences: int = 1
    published_url: str = ""
    section_heading: str = ""

    def to_dict(self):
        return asdict(self)


def span(cell, attr, rows_left):
    try:
        n = int(cell.get(attr, "1"))
    except ValueError:
        return 1
    if n == 0 and attr == "rowspan":
        return rows_left
    return max(1, min(n, 256))


class Table:
    """Map actual HTML cells into columns, including rowspans and colspans."""

    def __init__(self, table):
        rows = table.xpath("./tr|./thead/tr|./tbody/tr|./tfoot/tr")
        self.lines = []
        self.index = {}
        self.headers = {}
        active = {}
        for i, row in enumerate(rows):
            line = {c: cell for c, (until, cell) in active.items() if until > i}
            cells = row.xpath("./th|./td")
            col = 0
            for cell in cells:
                while col in line:
                    col += 1
                self.index[cell] = (i, col)
                for c in range(col, col + span(cell, "colspan", 1)):
                    line[c] = cell
                    active[c] = (i + span(cell, "rowspan", len(rows) - i), cell)
                col += span(cell, "colspan", 1)
            self.lines.append(line)
            semantic = bool(row.xpath("parent::thead")) or bool(
                cells and all(x.tag == "th" and x.get("scope") != "row" for x in cells)
            )
            legacy = (
                i <= 2
                and bool(cells)
                and not row.xpath(".//a[@href]|.//button")
                and any(x.xpath(".//b|.//strong") for x in cells)
            )
            if semantic or legacy:
                for c, cell in line.items():
                    t = visible(cell)
                    if t:
                        self.headers.setdefault(c, []).append((i, t))

    def filing_title(self, cell):
        row, _ = self.index[cell]
        fields = {}
        for c, field in self.lines[row].items():
            heading = next((t for j, t in reversed(self.headers.get(c, [])) if j < row), "")
            fields[heading.casefold()] = visible(field)
        form = fields.get("form", "")
        date = fields.get("filing date", "")
        if date and fields.get("description") and re.fullmatch(r"[0-9A-Z]+(?:[-/][0-9A-Z]+)*", form):
            return f"Form {form} — {date} — {fields['description']}"
        return ""

    def context(self, cell):
        i, col = self.index[cell]

        def header(c):
            return next((t for j, t in reversed(self.headers.get(c, [])) if j < i), "")

        names = []
        year = ""
        seen = set()
        for c, other in self.lines[i].items():
            if other in seen or other is cell:
                continue
            seen.add(other)
            raw = visible(other)
            if YEAR.fullmatch(raw):
                year = year or raw
            if label(raw):
                names.append((other, raw, bool(TITLE_HEADER.fullmatch(header(c))), c))
        return names, year, header(col)


def local_candidates(scope, branch):
    # A neighboring heading is stronger than boilerplate elsewhere in a card.
    headings = []
    plain = []
    for child in scope:
        if (
            child is branch
            or not isinstance(child.tag, str)
            or child.tag in {"ul", "ol", "table", "article", "section"}
        ):
            continue
        for el in [child, *child.iterdescendants()]:
            if (
                el.tag in HEADINGS
                or "title" in (el.get("class") or "").lower().replace("subtitle", "")
                or el.get("role") == "heading"
            ):
                raw = visible(el)
                if label(raw):
                    headings.append((el, raw))
        raw = visible(child)
        if label(raw):
            plain.append((child, raw))
    raw_text = compact(scope.text)
    if label(raw_text):
        plain.append((scope, raw_text))
    # Inline text following an icon/button belongs to the same container too.
    tail = compact(branch.tail)
    if label(tail):
        plain.append((scope, tail))
    bold = [(el, raw) for el, raw in plain if el.tag in ("strong", "b", "label")]
    return headings or bold or plain


def one(candidates):
    values = {label(raw) for _, raw in candidates if label(raw)}
    if len(values) != 1:
        return None
    return next((el, raw) for el, raw in candidates if label(raw) in values)


def period_value(raw):
    # Publishers sometimes include a file extension in the displayed fiscal year.
    text = re.sub(r"\.pdf$", "", compact(raw), flags=re.I).strip()
    return text if YEAR.fullmatch(text) else ""


def cover_period(control, targets):
    if not control.xpath(".//img"):
        return None
    branch = control
    for scope in control.iterancestors():
        if scope.tag in {"article", "main", "body", "table", "html"}:
            break
        for sibling in branch.itersiblings(preceding=True):
            if targets.get(sibling):
                return None
            raw = visible(sibling)
            if not raw:
                continue
            if period_value(raw) and sibling.xpath("self::h2|self::h3|.//h2|.//h3"):
                return sibling, raw
            return None
        if len(targets[scope]) > 1:
            break
        branch = scope
    return None


def archive_heading(control):
    # A repeated grid of year-heading cards under a single named report archive.
    for scope in control.iterancestors():
        if scope.tag in {"html", "body", "main"}:
            break
        intro = scope.xpath("./*[1]")
        if not intro:
            continue
        heads = intro[0].xpath("self::h1|self::h2|.//h1|.//h2")
        if len(heads) != 1:
            continue
        text = visible(heads[0])
        if visible(intro[0]) != text or not re.fullmatch(
            r".{1,70}\b(?:reports?|accounts)", text, re.I
        ):
            continue
        years = {
            visible(h) for h in scope.xpath(".//h2|.//h3") if period_value(visible(h))
        }
        if len(years) >= 2:
            return heads[0], text
    return None


def section_label(control, targets, period):
    """Find an owning heading. Never cross a previous PDF to label an unnamed peer."""
    branch = control
    for scope in control.iterancestors():
        if scope.tag in {"html", "body", "nav", "footer", "table"}:
            break
        for sibling in branch.itersiblings(preceding=True):
            if not isinstance(sibling.tag, str):
                continue
            if targets.get(sibling) or sibling.tag in {"a", "article", "li"}:
                if not period:
                    return None
                break
            raw = visible(sibling)
            if not raw:
                continue
            headings = [
                node
                for node in sibling.iter()
                if node.tag in HEADINGS | {"b", "strong"}
                or node.get("role") == "heading"
            ]
            candidate = next(
                (node for node in headings if visible(node) == raw and label(raw)), None
            )
            if candidate is None:
                break
            # For an unnamed first attachment in a multi-document panel, require
            # its displayed heading to agree with the panel's own identifier.
            tokens = re.findall(r"[^\W_]+", raw.casefold())
            panel = re.findall(r"[^\W_]+", scope.get("id", "").casefold())
            named_panel = bool(tokens) and panel[-len(tokens) :] == tokens
            if period or len(targets[scope]) == 1 or named_panel:
                return candidate, raw
            return None
        if not period and (
            scope.tag in {"article", "li", "td", "th"}
            or re.search(
                r"(?:^|[-_\s])(?:card|list-item)(?:$|[-_\s])",
                scope.get("class", ""),
                re.I,
            )
        ):
            return None
        branch = scope
    return None


def extract_documents(page_url, markup, *, encoding=None, known_pdf_urls=()):
    """Return each distinct publisher label per URL on the page. Keep query IDs intact."""
    if (
        isinstance(markup, bytes)
        and not encoding
        and not re.search(rb"<meta[^>]*charset", markup[:8192], re.I)
    ):
        try:
            markup = markup.decode("utf-8-sig")
        except UnicodeDecodeError:
            pass  # Let the HTML parser use its fallback encoding.
    parser = lxml_html.HTMLParser(encoding=encoding, remove_comments=True, no_network=True)
    root = lxml_html.document_fromstring(markup, parser=parser)
    tree = root.getroottree()
    base = urljoin(page_url, root.xpath("string((//base[@href])[1]/@href)"))
    by_id = {n.get("id"): n for n in root.xpath("//*[@id]")}
    known = {urldefrag(urljoin(base, u))[0] for u in known_pdf_urls}
    controls = {}
    targets = defaultdict(set)
    for el in root.xpath(CONTROL_QUERY):
        found = pdf_target(el, base, known)
        if found:
            controls[el] = found
            for p in el.iterancestors():
                targets[p].add(found[0])
    tables = {}
    by_url = defaultdict(list)
    for el, (url, basis, published_url) in controls.items():
        doc = Document(page_url, url, link_basis=basis, published_url=published_url)

        def matched(node, raw, source, title=None, status="matched"):
            return replace(
                doc,
                title=title or label(raw),
                title_source=source,
                status=status,
                evidence=compact(raw),
                evidence_xpath=tree.getpath(node),
            )

        cell = next((p for p in el.iterancestors() if p.tag in ("td", "th")), None)
        names = []
        filing = ""
        if cell is not None:
            table = next(cell.iterancestors("table"), None)
            if table is not None:
                if table not in tables:
                    tables[table] = Table(table)
                grid = tables[table]
                if cell in grid.index:
                    filing = grid.filing_title(cell)
                    names, doc.row_context, doc.column_context = grid.context(cell)
        raw = visible(el)
        # Some press cards put a date/category above the actual headline.
        paragraphs = [visible(node) for node in el.xpath("./p") if visible(node)]
        if len(paragraphs) == 2 and re.match(r"^\d{2}[-/.]\d{2}[-/.]\d{4}\s*[-–]", paragraphs[0]):
            raw = paragraphs[1]
        result = matched(el, raw, "link_text") if label(raw) else None
        if filing and (result is None or re.fullmatch(r"view (?:pdf|document)", raw, re.I)):
            result = matched(cell, filing, "filing_row", filing, "composed")
        # A second document in this row can have its own completely different name.
        # Never take another PDF control as this PDF's row title.
        if result is None and names:
            usable = [
                (cell2, s, preferred)
                for cell2, s, preferred, _ in names
                if not targets.get(cell2)
            ]
            preferred = [(cell2, s) for cell2, s, pref in usable if pref]
            row = one(preferred or [(cell2, s) for cell2, s, _ in usable])
            if row:
                result = matched(*row, "table_row")
        limited = None
        if result is None:
            branch = el
            for scope in el.iterancestors():
                if (
                    scope.tag
                    in (
                        "html",
                        "body",
                        "main",
                        "table",
                        "tr",
                        "thead",
                        "tbody",
                        "nav",
                        "footer",
                    )
                    or len(targets[scope]) > 1
                ):
                    break
                # Keep an explicit period or displayed filename as a last resort.
                for sibling in scope:
                    if sibling is branch or not isinstance(sibling.tag, str):
                        continue
                    val = visible(sibling)
                    if limited is None and period_value(val):
                        limited = matched(
                            sibling,
                            val,
                            "period_label",
                            period_value(val),
                            "period_only",
                        )
                if scope.tag in {"div", "article", "section"} and len(targets[scope]) == 1:
                    headings = scope.xpath("./h1")
                    if len(headings) == 1 and label(visible(headings[0])) and len(scope.xpath(".//a[@href]")) == 1:
                        result = matched(headings[0], visible(headings[0]), "nearby_heading")
                        break
                opts = local_candidates(scope, branch)
                found = one(opts)
                if found:
                    result = matched(
                        *found,
                        "nearby_heading" if found[0].tag in HEADINGS else "same_item",
                    )
                    break
                if (
                    opts
                    or scope.tag in ("li", "article", "td", "th", "figure")
                    or re.search(
                        r"(?:^|[-_\s])(?:card|list-item)(?:$|[-_\s])",
                        scope.get("class", ""),
                        re.I,
                    )
                ):
                    break
                branch = scope
        if result is None:
            ids = [
                by_id[i]
                for i in el.get("aria-labelledby", "").split()
                if i in by_id and by_id[i] is not el
            ]
            a11y = [
                ("aria_labelledby", " ".join(visible(n) for n in ids)),
                ("aria_label", el.get("aria-label")),
                ("link_title", el.get("title")),
                ("image_alt", " ".join(el.xpath(".//img/@alt"))),
                ("image_alt", el.get("alt")),
                (
                    "svg_title",
                    el.xpath(
                        'string(.//*[local-name()="svg"]/*[local-name()="title"])'
                    ),
                ),
            ]
            for source, value in a11y:
                if label(value):
                    result = matched(el, value, source)
                    break
        if result is None and doc.row_context and label(doc.column_context):
            joined = f"{doc.column_context} — {doc.row_context}"
            result = matched(cell, joined, "table_headers", joined, "composed")
        if result is None and period_value(raw):
            limited = matched(el, raw, "period_label", period_value(raw), "period_only")
        if result is None:
            if limited is None:
                cover = cover_period(el, targets)
                if cover:
                    node, year = cover
                    limited = matched(
                        node, year, "period_label", period_value(year), "period_only"
                    )
            period = (
                limited.title if limited and limited.status == "period_only" else ""
            )
            section = section_label(el, targets, period)
            if section is None and period and el.xpath(".//img"):
                section = archive_heading(el)
            if section:
                node, heading = section
                if period:
                    result = replace(
                        limited,
                        title=f"{heading} — {period}",
                        status="composed",
                        title_source="section_and_period",
                        section_heading=heading,
                        row_context=period,
                    )
                else:
                    result = matched(node, heading, "section_heading")

        if result is None and re.fullmatch(r"[^/\\]{1,180}\.pdf", raw, re.I):
            limited = matched(el, raw, "displayed_filename", raw, "filename_only")
        by_url[url].append(result or limited or doc)

    results = []
    # Keep both names if the publisher uses different wording for the same URL.
    # Collapse redundant thumbnails and repeated copies of the same label.
    rank = (
        "link_text",
        "table_row",
        "nearby_heading",
        "same_item",
        "aria_labelledby",
        "aria_label",
        "link_title",
        "image_alt",
        "svg_title",
        "filing_row",
        "table_headers",
        "section_heading",
        "section_and_period",
        "period_label",
        "displayed_filename",
        "no_local_title",
    )
    for versions in by_url.values():
        named = defaultdict(list)
        visible_sources = {"link_text", "table_row", "nearby_heading", "same_item"}
        has_visible_name = any(
            d.title and d.title_source in visible_sources for d in versions
        )
        for item in versions:
            if has_visible_name and item.title_source in {"image_alt", "svg_title"}:
                continue
            if item.title:
                fragment = urlsplit(item.published_url).fragment
                target = "" if fragment.casefold() == "page=1" else fragment
                named[item.title, item.row_context, target].append(item)
        if not named:
            results.append(replace(versions[0], occurrences=len(versions)))
            continue
        for copies in named.values():
            best = min(copies, key=lambda d: rank.index(d.title_source))
            count = len(versions) if len(named) == 1 else len(copies)
            results.append(replace(best, occurrences=count))
    return results


# Asian Paints' public annual report list

@dataclass
class ReportList:
    url: str
    year: str


def asian_paints_list(page_url, markup, encoding=None):
    if urlsplit(page_url).hostname not in {"asianpaints.com", "www.asianpaints.com"}:
        return None
    root = lxml_html.document_fromstring(markup, parser=lxml_html.HTMLParser(encoding=encoding))
    for control in root.xpath('//*[@data-filelocation and @data-yearquerter="year"]'):
        folder = control.get("data-filelocation").rstrip("/")
        if not folder.endswith("/investors/annual-reports"):
            continue
        panels = control.xpath('ancestor::*[.//*[@id="assetListing"]][1]')
        if panels and panels[0].xpath('.//*[@id="assetListing"]//a[@download]'):
            return None  # A browser already populated this list.
        choices = control.xpath(".//li")
        if not choices:
            raise ValueError("The annual report selector contains no fiscal years")
        year = compact(
            control.xpath('string(.//input[@id="selectYearDrop"]/@value)')
        ) or compact(choices[0].text_content())
        query = urlencode(
            {"fileLocation": folder + "/" + year, "yearData": year, "variant": ""}
        )
        endpoint = urljoin(
            page_url, "/apcolourcatalogue/financialresults/dropdown.json"
        )
        return ReportList(endpoint + "?" + query, year)
    return None


def feed_documents(page_url, report_list, payload):
    entries = payload.get("assetMetaData") if isinstance(payload, dict) else None
    if not isinstance(entries, list) or not entries:
        raise ValueError("The public annual report list is empty or has changed format")
    docs = []
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError("Invalid entry in the public annual report list")
        if entry.get("fileType") != "pdf-file":
            continue
        href = entry.get("filePath")
        if not isinstance(href, str) or not href.strip():
            raise ValueError("A PDF card is missing its link")
        url = urljoin(page_url, href)
        if urlsplit(url).scheme not in {"http", "https"}:
            raise ValueError("Unsupported PDF link in the annual report list")
        # These are the visible paragraphs rendered above the site's Download PDF button.
        title = compact(entry.get("assetTitle") or entry.get("assetDescOne"))
        docs.append(
            Document(
                page_url=page_url,
                pdf_url=url,
                published_url=url,
                title=title,
                status="matched" if title else "review",
                title_source="publisher_list" if title else "no_local_title",
                evidence=title,
                section_heading=report_list.year,
                link_basis="publisher_pdf_hint",
            )
        )
    if not docs:
        raise ValueError("The annual report list returned no PDF cards")
    return docs


def publisher_json_titles(payload):
    """Read explicit title/link pairs used to render publisher download cards."""
    if not isinstance(payload, dict):
        return
    for entry in payload.get("entries") or ():
        if isinstance(entry, dict):
            for pdf in entry.get("pdfs") or ():
                if isinstance(pdf, dict) and isinstance(pdf.get("pdfTitle"), str):
                    for field in ("previewLink", "downloadLink"):
                        if isinstance(pdf.get(field), str) and pdf[field] and pdf["pdfTitle"].strip():
                            yield pdf[field], pdf["pdfTitle"].strip()
    for item in payload.get("items") or ():
        if not isinstance(item, dict) or not isinstance(item.get("heading"), str):
            continue
        document = item.get("document")
        link = document.get("link") if isinstance(document, dict) else None
        if isinstance(link, dict) and isinstance(link.get("href"), str) and item["heading"].strip():
            yield link["href"], item["heading"].strip()
            yield link["href"].split("?")[0], item["heading"].strip()


def public_card_list_url(page_url, soup):
    host = urlsplit(page_url).hostname
    if host == "www.baywa.com":
        tag = soup.find("script", id="mediacenter-config")
        if tag and tag.string:
            config = json.loads(tag.string)
            if config.get("apiEndpoint") == "https://www.baywa.com/restservices/downloadcenter":
                return config["apiEndpoint"] + "?" + config.get("apiRouteParams", "")
    if host == "poonawallafincorp.com" and soup.select_one("a[onclick*=shareholdingPattern]"):
        query = urlencode({"filter": "(category eq 'investorInfo') and (investorInfoSubCategory eq 'shareholdingPattern')",
                           "restrictFields": "actions,creator,status", "pageSize": 10000})
        return urljoin(page_url, "/o/c/investorsreportanddocuments/") + "?" + query
    return None


def published_title_index(base_url, markup, known_urls=(), extra_documents=()):
    """Select a publisher label for each document identity used by the monitor."""
    if not markup.strip():
        return {}
    documents = extract_documents(base_url, markup, known_pdf_urls=known_urls)
    index = {}
    ranks = {}
    status_rank = {"matched": 4, "composed": 3, "period_only": 2, "filename_only": 1}
    for doc in [*documents, *extra_documents]:
        if not doc.title:
            continue
        key = normalize_url_key(doc.pdf_url)
        rank = (status_rank.get(doc.status, 0),
                urlparse(doc.published_url).fragment.lower() in ("", "page=1"))
        if key not in ranks or rank > ranks[key]:
            ranks[key] = rank
            index[key] = (doc.title, doc.title_source)
    return index


def is_document_link(url):
    lower = url.lower()

    if is_image_or_asset_url(lower):
        return False

    if ".pdf" in lower:
        return True

    if ".ashx" in lower:
        return True

    if "/static-files/" in lower:
        return True

    return False


def is_click_document_candidate(url):
    lower = url.lower()

    if is_image_or_asset_url(lower):
        return False

    if is_document_link(lower):
        return True

    if "/download" in lower:
        return True

    if "/downloads/" in lower:
        return True

    if "/media/" in lower:
        return True

    if "/upload" in lower:
        return True

    if "/uploads/" in lower:
        return True

    if "/storage/" in lower:
        return True

    if "/files/" in lower:
        return True

    return False


def is_navigation_link(url):
    lower = url.lower()

    if is_image_or_asset_url(lower):
        return True

    if "#" in lower and not is_document_link(lower):
        return True

    if lower.endswith("/"):
        return True

    if lower.endswith(".html"):
        return True

    if lower.endswith(".aspx"):
        return True

    return False
def parse_source_url(raw_source_url):
    """
    Allow per-URL fallback control from CSV.

    Example:
    Fallback/https://www.ril.com/investors/financial-reporting/online-annual-report

    This means:
    - actual URL = https://www.ril.com/investors/financial-reporting/online-annual-report
    - force browser fallback = True
    """

    raw_source_url = html.unescape((raw_source_url or "").strip())

    fallback_prefixes = [
        "fallback/",
        "fallback:"
    ]

    lower = raw_source_url.lower()

    for prefix in fallback_prefixes:
        if lower.startswith(prefix):
            clean_url = raw_source_url[len(prefix):].strip()

            return {
                "source_url": clean_url,
                "force_browser_fallback": True
            }

    return {
        "source_url": raw_source_url,
        "force_browser_fallback": False
    }


def should_use_browser_fallback(source_url, force_browser_fallback=False):
    if source_url in browser_attempted_sources:
        return False
    if force_browser_fallback:
        return True
    if not ENABLE_BROWSER_FALLBACK:
        return False
    strategy = source_strategies.get(source_url, {})
    if (strategy.get("browser_required") is False
        and strategy.get("html_fingerprint") == source_page_fingerprints.get(source_url, "unfetched")
        and time.time() - strategy.get("checked_at", 0) < 7 * 86400):
        return False
    return True


def needs_browser_probe(source_url):
    """True when the learning pass should open this source in the browser: it has no saved strategy yet,
    or (when BROWSER_REPROBE_DAYS is set) the saved one is too old."""
    if not (BROWSER_PROBE_UNKNOWN and ENABLE_BROWSER_FALLBACK):
        return False
    strategy = source_strategies.get(source_url)
    if not strategy:
        return True
    if BROWSER_REPROBE_DAYS > 0 and time.time() - strategy.get("checked_at", 0) > BROWSER_REPROBE_DAYS * 86400:
        return True
    return False
def source_url_has_hash(source_url):
    return "#" in source_url


def get_hash_fragments(source_url):
    parsed = urlparse(source_url)
    fragment = parsed.fragment

    if not fragment:
        return []

    parts = [p for p in fragment.split("#") if p.strip()]

    cleaned_parts = []

    for part in parts:
        raw = unquote(part.strip())
        text = raw.replace("-", " ").replace("_", " ")
        text = normalize_text(text)

        if text:
            cleaned_parts.append({
                "raw": raw,
                "text": text
            })

    return cleaned_parts


def get_iframe_soups(source_url, soup):
    iframe_soups = []

    iframe_tags = soup.find_all("iframe")

    for iframe in iframe_tags:
        iframe_src = iframe.get("src")

        if not iframe_src:
            continue

        iframe_url = urljoin(source_url, iframe_src)
        # PDF/embed links are already captured by static extraction; fetching them
        # again as HTML can download large files without adding any documents.
        if is_document_link(iframe_url):
            continue
        if re.search(r"youtube\.com/|youtu\.be/|google\.com/maps/|recaptcha", iframe_url, re.I):
            continue

        try:
            print(f"Checking iframe: {iframe_url}")

            iframe_response = fetch_url(iframe_url)

            if iframe_response is None:
                print("Iframe failed to fetch")
                continue

            print("Iframe status:", iframe_response.status_code)

            if iframe_response.status_code == 200:
                iframe_soup = BeautifulSoup(iframe_response.text, "html.parser")
                iframe_soups.append({
                    "iframe_url": iframe_url,
                    "soup": iframe_soup
                })

        except Exception as e:
            print(f"Iframe error: {e}")

    return iframe_soups


def extract_links_from_soup(soup, base_url, source_url, seen, label="KEPT"):
    docs_found = []

    publishing_url = base_url
    markup = str(soup)
    base = soup.find("base", href=True)
    if base:
        base_url = urljoin(base_url, base["href"])
    feed_docs = []
    try:
        report_list = asian_paints_list(base_url, markup) if markup.strip() else None
        endpoint = report_list.url if report_list else public_card_list_url(publishing_url, soup)
        if endpoint:
            response = fetch_url(endpoint)
            if response is None:
                raise ValueError("The publisher report list could not be fetched")
            response.raise_for_status()
            payload = response.json()
            if report_list:
                feed_docs = feed_documents(base_url, report_list, payload)
            else:
                for href, title in publisher_json_titles(payload):
                    target = urljoin(base_url, href)
                    if is_document_link(target):
                        feed_docs.append(Document(publishing_url, target, published_url=target,
                                                  title=title, status="matched", title_source="publisher_list"))
    except (requests.RequestException, ValueError) as error:
        add_issue(source_url, "PUBLISHER_LIST_ERROR", error_message=str(error))

    links = list(soup.find_all(["a", "area"]))
    extra_urls = {doc.pdf_url for doc in feed_docs}
    for tag in soup.find_all(True):
        for attr in ("data-href", "data-url", "data-file", "data-download", "data-src", "data-link", "data-pdf", "data-pdf-url", "data-download-url", "src", "data"):
            value = tag.get(attr)
            if isinstance(value, str) and (is_document_link(value) or download_candidate(value)):
                extra_urls.add(value)
        extra_urls.update(embedded_pdf_links(tag.get("onclick", "")))
    for script in soup.find_all("script"):
        extra_urls.update(embedded_pdf_links(script.string or script.get_text()))
    for value in sorted(extra_urls):
        synthetic = soup.new_tag("a", href=value)
        links.append(synthetic)

    candidates = []
    confirmed = {}
    for link in links:
        href = link.get("href")

        if not href:
            continue

        full_url = urljoin(base_url, href)
        href_lower = full_url.lower()
        is_pdf = is_document_link(full_url)
        if not is_pdf and (download_candidate(full_url) or link.has_attr("download") or
                           (urlparse(full_url).hostname or "").endswith(".directus.app") and
                           urlparse(full_url).path.startswith("/assets/")):
            if full_url not in confirmed:
                confirmed[full_url] = normalize_url_key(full_url) in known_document_urls or confirms_pdf(full_url)
            is_pdf = confirmed[full_url]

        if not is_pdf and not ENABLE_RAW_LINKS:
            continue
        if is_pdf and normalize_url_key(full_url) in seen:
            continue

        candidates.append((link, full_url, is_pdf))

    title_index = published_title_index(
        publishing_url, markup, (url for _, url, is_pdf in candidates if is_pdf), feed_docs
    ) if candidates else {}
    for link, full_url, is_pdf in candidates:
        href_lower = full_url.lower()
        if is_pdf and normalize_url_key(full_url) in seen:
            continue
        if is_pdf:
            title, title_source = title_index.get(normalize_url_key(full_url), ("Unknown Title", "no_local_title"))
        else:
            title, title_source = link.get_text(" ", strip=True), "link_text"
        if ENABLE_RAW_LINKS:
            raw_links.append({
            "company": source_url,
            "text": title,
            "title_source": title_source,
            "url": full_url
            })

        if is_pdf:
            duplicate_key = normalize_url_key(full_url)

            if duplicate_key in seen:
                continue

            seen.add(duplicate_key)
            record_link_document(source_url, title, full_url)

            if not mark_document_seen(full_url):
                print(f"GLOBAL DUPLICATE SKIPPED → {title}")
                continue

            print(f"{label} → {title} [{title_source}]")

            doc = {
                "company": source_url,
                "document_title": title,
                "document_title_source": title_source,
                "document_url": full_url
            }

            output_data.append(doc)
            docs_found.append(doc)

            continue

        if is_navigation_link(href_lower):
            continue

    return docs_found


def scan_http_pagination(soup, base_url, source_url, seen):
    """Follow explicit same-host pagination without opening Chromium."""
    visited = {url_key(base_url)}
    for _ in range(100):
        candidates = soup.select("a[rel~=next]")
        candidates += [a for a in soup.find_all("a", href=True)
            if re.fullmatch(r"\s*(next(?: page)?|older(?: reports)?|load more|show more)\s*", a.get_text(), re.I)]
        next_url = None
        for tag in candidates:
            url = urljoin(base_url, tag.get("href", ""))
            if urlparse(url).netloc == urlparse(base_url).netloc and url_key(url) not in visited and not url.startswith(base_url + "#"):
                next_url = url
                break
        if next_url is None:
            return
        visited.add(url_key(next_url))
        response = fetch_url(next_url)
        if response is None or response.status_code != 200:
            add_issue(source_url, "PAGINATION_FETCH_FAILED", error_message=next_url)
            return
        base_url = response.url or next_url
        soup = BeautifulSoup(response.text, "html.parser")
        extract_links_from_soup(soup, base_url, source_url, seen, label="PAGINATION KEPT")
    add_issue(source_url, "PAGINATION_CAPTURE_LIMIT", error_message="Reached 100 linked pages")


def extract_title_from_playwright_element(element):
    """Resolve click-only controls with the same local-context rules as ordinary links."""
    try:
        markup = element.evaluate("""el => {
            const root = el.closest("table,article,li,figure,[class~=card]") ||
                el.parentElement?.parentElement || el;
            const clone = root.cloneNode(true);
            const path = [];
            for (let n = el; n !== root; n = n.parentElement)
                path.unshift(Array.prototype.indexOf.call(n.parentElement.children, n));
            let target = clone;
            for (const i of path) target = target.children[i];
            target.removeAttribute("href");
            target.setAttribute("data-pdf", "https://click.invalid/target.pdf");
            return clone.outerHTML;
        }""")
        marker = "https://click.invalid/target.pdf"
        return published_title_index(marker, markup).get(normalize_url_key(marker), ("", ""))[0]
    except BrowserBudgetExceeded:
        raise
    except Exception:
        return ""


def should_trigger_report_card_fallback(soup, docs_captured_for_url):
    """Look for unresolved document controls, not country menus or footer tabs."""
    document_words = re.compile(r"report|document|download|pdf|financial|sustainab|governance|polic|disclosure|annual|20\d{2}", re.I)
    for element in soup.select("select, button, [role=tab], [aria-expanded='false']"):
        if element.find_parent(["nav", "header", "footer"]):
            continue
        if any(is_document_link(str(element.get(attr, ""))) for attr in
               ("href", "data-file", "data-url", "data-href", "data-download")):
            continue  # already exposed and captured by the HTTP extractor
        label = normalize_text(element.get_text(" ", strip=True) + " " +
            str(element.get("aria-label", "")) + " " + str(element.get("aria-controls", "")))
        if re.search(r"cookie|consent|language|country|search|menu", label, re.I):
            continue
        if element.name == "select":
            if len(re.findall(r"\b20\d{2}\b", label)) >= 2:
                return True
        elif re.search(r"load more|show more|next page", label, re.I):
            return True
        elif document_words.search(label):
            return True
    for link in soup.find_all("a", href=True):
        if link.find_parent(["nav", "header", "footer"]) or is_document_link(link["href"]):
            continue
        text = normalize_text(link.get_text(" ", strip=True))
        if (re.search(REPORT_CARD_KEYWORD_REGEX, text, re.I)
            and re.search(r"\b20\d{2}\b", text)
            and link.find_parent(class_=re.compile(r"report|document|publication|card", re.I))):
            return True
    return False


def browser_click_fallback(source_url, existing_keys):
    if not DEFER_BROWSER:
        return browser_click_capture(source_url, existing_keys)
    browser_attempted_sources.add(source_url)
    browser_jobs.setdefault(source_url, {
        "source_url": source_url, "existing_keys": set(existing_keys),
        "fingerprint": source_page_fingerprints.get(source_url, "")})
    browser_jobs[source_url]["existing_keys"].update(existing_keys)
    return []


def browser_click_capture(source_url, existing_keys):
    fallback_docs = []
    browser_deadline = time.monotonic() + float(os.environ.get("BROWSER_SOURCE_SECONDS", "30"))
    browser_attempted_sources.add(source_url)
    initial_existing_count = len(existing_keys)
    initial_issue_count = len(issue_rows)

    try:
        from playwright.sync_api import sync_playwright
    except BrowserBudgetExceeded:
        raise
    except Exception as e:
        print(f"Playwright not available: {e}")
        return fallback_docs

    print("Running enhanced browser fallback for failed/zero-doc/hash page...")

    captured = {}
    updated = set()

    def add_doc_from_url(found_url, title_hint="", confirmed_pdf=False, title_source="click_control"):
        full_url = urljoin(source_url, found_url)
        key = normalize_url_key(full_url)

        if key in existing_keys:
            if title_hint and key not in updated:
                row = captured.get(key)
                if row is None or row["document_title"] == "Unknown Title":
                    change = {"company": source_url, "document_url": full_url,
                              "document_title": title_hint, "document_title_source": title_source}
                    if row is not None:
                        row.update(change)
                    if BROWSER_TITLE_CALLBACK:
                        BROWSER_TITLE_CALLBACK(change)
                    updated.add(key)
            return

        if not confirmed_pdf and not is_click_document_candidate(full_url):
            return

        if not mark_document_seen(full_url):
            return

        title = title_hint or "Unknown Title"
        if not title_hint:
            title_source = "no_local_title"
        existing_keys.add(key)

        print(f"FALLBACK KEPT → {title} [{title_source}]")

        fallback_docs.append({
            "company": source_url,
            "document_title": title,
            "document_title_source": title_source,
            "document_url": full_url
        })
        captured[key] = fallback_docs[-1]
        if BROWSER_PROGRESS_CALLBACK is not None:
            BROWSER_PROGRESS_CALLBACK(fallback_docs[-1])

    def scan_soup_for_links(scan_soup, base_url):
        publishing_url = base_url
        base = scan_soup.find("base", href=True)
        if base:
            base_url = urljoin(base_url, base["href"])
        targets = set()
        for script in scan_soup.find_all("script"):
            if time.monotonic() > browser_deadline:
                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
            for value in embedded_pdf_links(script.string or script.get_text()):
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                targets.add(urljoin(base_url, value))
        for tag in scan_soup.find_all(True):
            if time.monotonic() > browser_deadline:
                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
            for attr in [
                "href",
                "src",
                "data-href",
                "data-url",
                "data-link", "data-pdf", "data-pdf-url", "data-download-url", "data",
                "data-file",
                "data-download",
                "data-src",
                "onclick"
            ]:
                value = tag.get(attr)

                if not value:
                    continue

                possible_values = [value]

                if attr == "onclick":
                    possible_values = re.findall(
                        r"""[^'"]+\.(?:pdf|ashx|aspx[^'"]*)""",
                        value,
                        flags=re.IGNORECASE
                    )

                    possible_values += re.findall(
                        r"""[^'"]*(?:/media/|/download|/downloads/|/files/|/uploads/|/storage/)[^'"]*""",
                        value,
                        flags=re.IGNORECASE
                    )

                for possible_value in possible_values:
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    full_url = urljoin(base_url, possible_value)

                    if not is_click_document_candidate(full_url) and normalize_url_key(full_url) not in existing_keys:
                        continue

                    targets.add(full_url)

        if targets:
            titles = published_title_index(publishing_url, str(scan_soup), targets)
            for url in sorted(targets):
                title, source = titles.get(normalize_url_key(url), ("", "no_local_title"))
                add_doc_from_url(url, title, title_source=source)

    def scan_all_rendered_content(page):
        try:
            html_content = page.content()
            main_soup = BeautifulSoup(html_content, "html.parser")
            scan_soup_for_links(main_soup, page.url or source_url)
        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Main page scan error: {e}")

        try:
            frames = page.frames
            print(f"Frames found: {len(frames)}")

            for frame in frames:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                try:
                    frame_url = frame.url or source_url

                    if frame_url == "about:blank":
                        continue

                    print(f"Scanning frame: {frame_url}")

                    frame_html = frame.content()
                    frame_soup = BeautifulSoup(frame_html, "html.parser")

                    scan_soup_for_links(frame_soup, frame_url)

                except BrowserBudgetExceeded:
                    raise
                except Exception as frame_error:
                    print(f"Frame scan error: {frame_error}")

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Frame collection error: {e}")
    def interact_with_year_dropdowns(page):
        """
        Generic year dropdown handler.

        This tries to interact with actual dropdowns/selectors instead of only
        generating URLs from the year in the URL.

        It handles:
        - native <select> dropdowns
        - custom dropdown buttons/divs
        - dropdowns inside iframes
        """

        try:
            print("Checking for real year dropdowns...")

            years_clicked_or_selected = set()

            def scan_after_year_change(year_label):
                print(f"Scanning after year dropdown change: {year_label}")

                settle(page, 2500)

                scan_all_rendered_content(page)

                

            def get_contexts_to_scan():
                """
                Return page + useful frames.
                Skip Cloudflare challenge frames.
                """

                contexts = []

                contexts.append({
                    "name": "main_page",
                    "context": page,
                    "url": page.url or source_url
                })

                try:
                    for frame in page.frames:
                        if time.monotonic() > browser_deadline:
                            raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                        frame_url = frame.url or ""

                        if not frame_url:
                            continue

                        frame_url_lower = frame_url.lower()

                        if "about:blank" in frame_url_lower:
                            continue

                        if "cloudflare.com" in frame_url_lower:
                            continue

                        contexts.append({
                            "name": "frame",
                            "context": frame,
                            "url": frame_url
                        })

                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    pass

                return contexts

            contexts_to_scan = get_contexts_to_scan()

            print(f"Year dropdown contexts to scan: {len(contexts_to_scan)}")

            for ctx_item in contexts_to_scan:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                ctx = ctx_item["context"]
                ctx_name = ctx_item["name"]
                ctx_url = ctx_item["url"]

                print(f"Checking year dropdowns in {ctx_name}: {ctx_url}")

               # -------------------------
            # 1. Native select dropdowns
            # -------------------------
            try:
                def get_fresh_context(original_context_url):
                    """
                    Re-find page/frame context after iframe reload.
                    This is needed because selecting a year can detach/reload the frame.
                    """

                    try:
                        current_contexts = get_contexts_to_scan()

                        # Prefer exact same URL first
                        for item in current_contexts:
                            if time.monotonic() > browser_deadline:
                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                            if item.get("url", "") == original_context_url:
                                return item.get("context")

                        # For Protasco / similar pages, prefer current general-meeting iframe
                        if "general-meeting" in original_context_url.lower():
                            for item in current_contexts:
                                if time.monotonic() > browser_deadline:
                                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                item_url = item.get("url", "").lower()

                                if "general-meeting" in item_url:
                                    return item.get("context")

                        # Fallback to first non-main useful frame
                        for item in current_contexts:
                            if time.monotonic() > browser_deadline:
                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                            item_url = item.get("url", "").lower()

                            if "cloudflare.com" in item_url:
                                continue

                            if item.get("name") == "frame":
                                return item.get("context")

                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        pass

                    return page


                for ctx_item in contexts_to_scan:
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    ctx = ctx_item["context"]
                    ctx_name = ctx_item["name"]
                    ctx_url = ctx_item["url"]

                    try:
                        select_elements = ctx.locator("select")
                        select_count = min(select_elements.count(), 10)

                        print(f"Native select dropdowns found in {ctx_name}: {select_count}")

                        for i in range(select_count):
                            if time.monotonic() > browser_deadline:
                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                            try:
                                select_el = select_elements.nth(i)

                                options = select_el.locator("option")
                                option_count = min(options.count(), 40)

                                year_options = []

                                for j in range(option_count):
                                    if time.monotonic() > browser_deadline:
                                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                    try:
                                        option = options.nth(j)
                                        option_text = normalize_text(option.inner_text(timeout=1000))
                                        option_value = option.get_attribute("value", timeout=1000)

                                        combined = f"{option_text} {option_value or ''}"

                                        year_match = re.search(r"\b20\d{2}\b", combined)

                                        if year_match:
                                            year_value = year_match.group(0)

                                            if year_value not in year_options:
                                                year_options.append(year_value)

                                    except BrowserBudgetExceeded:
                                        raise
                                    except Exception:
                                        continue

                                print(f"Year options found in native select in {ctx_name}: {year_options}")
                                # If the year dropdown is inside a content iframe whose URL contains a year,
                                # use the dropdown years to visit matching iframe URLs directly.
                                #
                                # This avoids cases where selecting a dropdown option navigates to an outer
                                # page that may be blocked by Cloudflare.
                                #
                                # Example:
                                # current iframe:
                                # https://ir2.chartnexus.com/protasco/investor-relations/general-meeting-2025.php
                                #
                                # dropdown years:
                                # 2026, 2025, 2024
                                #
                                # generated iframe URLs:
                                # general-meeting-2026.php
                                # general-meeting-2025.php
                                # general-meeting-2024.php

                                if ctx_name == "frame" and re.search(r"\b20\d{2}\b", ctx_url):
                                    ctx_url_lower = ctx_url.lower()

                                    if any(
                                        marker in ctx_url_lower
                                        for marker in [
                                            "general-meeting",
                                            "annual-general-meeting",
                                            "agm",
                                            "annual-report",
                                            "annual-reports",
                                            "reports",
                                            "results",
                                            "financial-results"
                                        ]
                                    ):
                                        original_url_before_iframe_visits = page.url or source_url

                                        for year_value in year_options[:15]:
                                            if time.monotonic() > browser_deadline:
                                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                            if year_value in years_clicked_or_selected:
                                                continue

                                            generated_iframe_url = re.sub(
                                                r"20\d{2}",
                                                str(year_value),
                                                ctx_url,
                                                count=1,
                                                flags=re.IGNORECASE
                                            )

                                            try:
                                                print(f"Visiting dropdown-derived iframe URL for year {year_value}: {generated_iframe_url}")

                                                page.goto(
                                                    generated_iframe_url,
                                                    wait_until="domcontentloaded",
                                                    timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000)))
                                                )
                                                settle(page, 2500)

                                                scan_all_rendered_content(page)

                                                years_clicked_or_selected.add(year_value)

                                            except BrowserBudgetExceeded:
                                                raise
                                            except Exception as iframe_year_error:
                                                print(f"Dropdown-derived iframe visit failed for {year_value}: {iframe_year_error}")

                                        try:
                                            page.goto(
                                                original_url_before_iframe_visits,
                                                wait_until="domcontentloaded",
                                                timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000)))
                                            )
                                            settle(page, 1000)
                                        except BrowserBudgetExceeded:
                                            raise
                                        except Exception:
                                            pass

                                        # Important:
                                        # Do not continue with normal select_option loop for this iframe,
                                        # because selecting options navigates to outer Cloudflare-blocked pages.
                                        continue

                                for year_value in year_options[:15]:
                                    if time.monotonic() > browser_deadline:
                                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                    if year_value in years_clicked_or_selected:
                                        continue

                                    try:
                                        # Re-acquire frame/select before every year selection.
                                        fresh_ctx = get_fresh_context(ctx_url)

                                        fresh_selects = fresh_ctx.locator("select")
                                        fresh_select_count = fresh_selects.count()

                                        if fresh_select_count == 0:
                                            print(f"No fresh native select found for year {year_value}")
                                            continue

                                        fresh_select_index = min(i, fresh_select_count - 1)
                                        fresh_select = fresh_selects.nth(fresh_select_index)

                                        print(f"Selecting native dropdown year by label/value in fresh context: {year_value}")

                                        selection_done = False

                                        try:
                                            fresh_select.select_option(label=year_value, timeout=5000)
                                            selection_done = True
                                        except BrowserBudgetExceeded:
                                            raise
                                        except Exception:
                                            try:
                                                fresh_select.select_option(value=year_value, timeout=5000)
                                                selection_done = True
                                            except BrowserBudgetExceeded:
                                                raise
                                            except Exception as select_error:
                                                print(f"Native year select failed for {year_value}: {select_error}")

                                        if not selection_done:
                                            continue

                                        settle(page, 2500)

                                        scan_after_year_change(year_value)

                                        # Mark handled only after successful selection + scan
                                        years_clicked_or_selected.add(year_value)

                                    except BrowserBudgetExceeded:
                                        raise
                                    except Exception as year_error:
                                        print(f"Native year processing failed for {year_value}: {year_error}")

                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                continue

                    except BrowserBudgetExceeded:
                        raise
                    except Exception as e:
                        print(f"Native select dropdown phase error in {ctx_name}: {e}")

            except BrowserBudgetExceeded:
                raise
            except Exception as e:
                print(f"Native select dropdown phase error: {e}")

            # -------------------------
            # 2. Custom dropdowns
            # -------------------------
            # This phase used to sit inside the except block above, so it only ran after the
            # native-select phase had crashed. It now runs for every page and frame, with its
            # own small time budget so it cannot use up the browser time that the later steps
            # (report pages, report cards, expanders) still need.
            custom_budget = min(CUSTOM_DROPDOWN_SECONDS, 0.3 * max(0.0, browser_deadline - time.monotonic()))
            custom_deadline = time.monotonic() + custom_budget
            try:
                custom_contexts = get_contexts_to_scan()
            except BrowserBudgetExceeded:
                raise
            except Exception:
                custom_contexts = [{"name": "main_page", "context": page, "url": page.url or source_url}]

            for ctx_item in custom_contexts:
                if time.monotonic() > custom_deadline:
                    break
                ctx = ctx_item["context"]
                ctx_name = ctx_item["name"]
                ctx_url = ctx_item["url"]

                try:
                    # First try specific dropdown-like controls.
                    dropdown_candidates = ctx.locator(
                        "button, [role='button'], [aria-haspopup], "
                        "[class*='dropdown'], [class*='select'], [class*='year'], "
                        "[id*='dropdown'], [id*='select'], [id*='year'], "
                        "a, div, span"
                    )

                    dropdown_count = min(dropdown_candidates.count(), 60)

                    print(f"Custom dropdown/control candidates found in {ctx_name}: {dropdown_count}")

                    for i in range(dropdown_count):
                        if time.monotonic() > custom_deadline:
                            break
                        if time.monotonic() > browser_deadline:
                            raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                        try:
                            dropdown = dropdown_candidates.nth(i)

                            dropdown_text = ""

                            try:
                                dropdown_text = normalize_text(dropdown.inner_text(timeout=1000))
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                dropdown_text = ""

                            dropdown_id = ""
                            dropdown_class = ""
                            dropdown_role = ""
                            dropdown_aria = ""

                            try:
                                dropdown_id = dropdown.get_attribute("id", timeout=500) or ""
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                pass

                            try:
                                dropdown_class = dropdown.get_attribute("class", timeout=500) or ""
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                pass

                            try:
                                dropdown_role = dropdown.get_attribute("role", timeout=500) or ""
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                pass

                            try:
                                dropdown_aria = dropdown.get_attribute("aria-haspopup", timeout=500) or ""
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                pass

                            combined_meta = normalize_text(
                                f"{dropdown_text} {dropdown_id} {dropdown_class} {dropdown_role} {dropdown_aria}"
                            ).lower()

                            # Candidate must look dropdown/year/select-like OR contain a year.
                            looks_like_dropdown = any(
                                marker in combined_meta
                                for marker in [
                                    "dropdown",
                                    "select",
                                    "year",
                                    "chosen",
                                    "current",
                                    "filter"
                                ]
                            )

                            has_year_text = bool(re.search(r"\b20\d{2}\b", combined_meta))

                            if not looks_like_dropdown and not has_year_text:
                                continue

                            # Avoid huge containers
                            if len(dropdown_text.split()) > 30:
                                continue

                            try:
                                dropdown.scroll_into_view_if_needed(timeout=3000)
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                pass

                            try:
                                print(f"Opening custom year dropdown/control in {ctx_name}: {dropdown_text or combined_meta[:80]}")

                                dropdown.click(timeout=4000, force=True)
                                settle(page, 1000)

                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                continue

                            # After opening dropdown, find year options in same context first.
                            year_options = ctx.locator(
                                "a, button, [role='option'], [role='menuitem'], "
                                "li, div, span"
                            ).filter(
                                has_text=re.compile(r"\b20\d{2}\b", re.IGNORECASE)
                            )

                            option_count = min(year_options.count(), 50)

                            print(f"Custom year options found after opening in {ctx_name}: {option_count}")

                            for j in range(option_count):
                                if time.monotonic() > custom_deadline:
                                    break
                                if time.monotonic() > browser_deadline:
                                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                try:
                                    option = year_options.nth(j)

                                    option_text = normalize_text(option.inner_text(timeout=1000))

                                    year_match = re.search(r"\b20\d{2}\b", option_text)

                                    if not year_match:
                                        continue

                                    year_value = year_match.group(0)

                                    if year_value in years_clicked_or_selected:
                                        continue

                                    # Avoid giant page containers
                                    if len(option_text.split()) > 20:
                                        continue

                                    years_clicked_or_selected.add(year_value)

                                    print(f"Clicking custom dropdown year in {ctx_name}: {year_value}")

                                    before_url = page.url

                                    # Many menus close after a selection. If this year is hidden,
                                    # open the menu again; if it is still hidden, skip it quickly
                                    # instead of waiting several seconds on a hidden element.
                                    try:
                                        if not option.is_visible():
                                            dropdown.click(timeout=2000, force=True)
                                            settle(page, 600)
                                        if not option.is_visible():
                                            print(f"Custom year option not visible, skipped: {year_value}")
                                            continue
                                    except BrowserBudgetExceeded:
                                        raise
                                    except Exception:
                                        pass

                                    try:
                                        option.scroll_into_view_if_needed(timeout=3000)
                                    except BrowserBudgetExceeded:
                                        raise
                                    except Exception:
                                        pass

                                    try:
                                        option.click(timeout=4000, force=True)
                                        settle(page, 2000)
                                    except BrowserBudgetExceeded:
                                        raise
                                    except Exception as option_error:
                                        print(f"Custom year option click failed for {year_value}: {option_error}")
                                        continue

                                    scan_after_year_change(year_value)

                                    # If clicking changed main page URL, return to previous URL
                                    if page.url != before_url:
                                        try:
                                            page.goto(before_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                                            settle(page, 1000)
                                        except BrowserBudgetExceeded:
                                            raise
                                        except Exception:
                                            pass

                                except BrowserBudgetExceeded:
                                    raise
                                except Exception:
                                    continue

                        except BrowserBudgetExceeded:
                            raise
                        except Exception:
                            continue

                except BrowserBudgetExceeded:
                    raise
                except Exception as e:
                    print(f"Custom year dropdown phase error in {ctx_name}: {e}")

            print(f"Year dropdown interaction complete. Years handled: {len(years_clicked_or_selected)}")

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Year dropdown interaction error: {e}")        
    def collect_year_dropdown_urls(page):
        """
        Collect year-based detail URLs from pages where documents are controlled
        by a year dropdown or year selector.
        """

        year_links = []
        seen_year_urls = set()

        try:
            current_url = page.url or source_url
            current_url_lower = current_url.lower()
            parsed_source = urlparse(source_url)

            try:
                page_text = normalize_text(page.locator("body").inner_text(timeout=3000))
            except BrowserBudgetExceeded:
                raise
            except Exception:
                page_text = ""

            page_text_lower = page_text.lower()

            context_hit = False

            try:
                context_hit = bool(
                    re.search(REPORT_CARD_KEYWORD_REGEX, page_text, flags=re.IGNORECASE)
                )
            except BrowserBudgetExceeded:
                raise
            except Exception:
                context_hit = False

            generic_context_hit = any(
                word in page_text_lower or word in current_url_lower
                for word in [
                    "agm",
                    "annual general meeting",
                    "general meeting",
                    "annual report",
                    "financial results",
                    "quarterly results",
                    "results",
                    "reports"
                ]
            )

            current_url_has_year = bool(re.search(r"20\d{2}", current_url_lower))

            if not context_hit and not generic_context_hit and not current_url_has_year:
                return year_links

            def add_year_url(candidate_url, title_hint=""):
                if not candidate_url:
                    return

                candidate_url = str(candidate_url).strip()

                if not candidate_url:
                    return

                full_url = urljoin(current_url, candidate_url)
                parsed_full = urlparse(full_url)

                if parsed_full.netloc != parsed_source.netloc:
                    return

                full_url = parsed_full._replace(fragment="").geturl()
                full_url_lower = full_url.lower()

                if is_image_or_asset_url(full_url_lower):
                    return

                if is_document_link(full_url_lower):
                    return

                if not re.search(r"20\d{2}", full_url_lower):
                    return

                key = normalize_url_key(full_url)

                if key in seen_year_urls:
                    return

                seen_year_urls.add(key)

                year_links.append({
                    "url": full_url,
                    "title": title_hint or clean_title_from_url(full_url) or "Year dropdown page"
                })

            def replace_year_in_current_url(year_value):
                if not re.search(r"20\d{2}", current_url):
                    return ""

                return re.sub(
                    r"20\d{2}",
                    str(year_value),
                    current_url,
                    count=1,
                    flags=re.IGNORECASE
                )

            if current_url_has_year and any(
                marker in current_url_lower
                for marker in [
                    "/agm/",
                    "general-meeting",
                    "annual-general-meeting",
                    "annual-report",
                    "annual-reports",
                    "/reports/",
                    "/results/",
                    "financial-results"
                ]
            ):
                year_match = re.search(r"20\d{2}", current_url_lower)

                if year_match:
                    current_year = int(year_match.group(0))

                    for year in range(current_year, current_year - 11, -1):
                        if time.monotonic() > browser_deadline:
                            raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                        generated_url = replace_year_in_current_url(year)
                        add_year_url(generated_url, f"Year {year}")

            try:
                html_content = page.content()
                soup = BeautifulSoup(html_content, "html.parser")

                for tag in soup.find_all(True):
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    tag_text = normalize_text(tag.get_text(" ", strip=True))

                    for attr in [
                        "href",
                        "value",
                        "data-url",
                        "data-href",
                        "data-link",
                        "data-target",
                        "data-year",
                        "onclick"
                    ]:
                        value = tag.get(attr)

                        if not value:
                            continue

                        possible_values = [value]

                        if attr == "onclick":
                            possible_values += re.findall(
                                r"""[^'"]*(?:20\d{2}|/agm/|annual-report|annual-reports|general-meeting|annual-general-meeting|financial-results|/reports/|/results/)[^'"]*""",
                                value,
                                flags=re.IGNORECASE
                            )

                        for possible_value in possible_values:
                            if time.monotonic() > browser_deadline:
                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                            possible_value_text = str(possible_value).strip()

                            if not possible_value_text:
                                continue

                            if re.fullmatch(r"20\d{2}", possible_value_text):
                                generated_url = replace_year_in_current_url(possible_value_text)

                                if generated_url:
                                    add_year_url(generated_url, f"Year {possible_value_text}")

                                continue

                            if re.search(r"20\d{2}", possible_value_text):
                                if any(
                                    marker in possible_value_text.lower()
                                    for marker in [
                                        "agm",
                                        "general-meeting",
                                        "annual-general-meeting",
                                        "annual-report",
                                        "annual-reports",
                                        "reports",
                                        "results",
                                        "financial-results"
                                    ]
                                ):
                                    add_year_url(possible_value_text, tag_text)

            except BrowserBudgetExceeded:
                raise
            except Exception as scan_error:
                print(f"Year dropdown HTML scan error: {scan_error}")

            year_links.sort(
                key=lambda x: x.get("url", ""),
                reverse=True
            )

            print(f"Year dropdown URLs discovered: {len(year_links)}")

            for item in year_links[:10]:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                print(f"Year dropdown candidate: {item.get('url')}")

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Year dropdown URL collection error: {e}")

        return year_links[:12]


    def visit_year_dropdown_pages(page):
        """
        Visit year-based pages discovered from dropdown/select/year-selector pages.
        """

        try:
            year_links = collect_year_dropdown_urls(page)

            if not year_links:
                return

            original_url = page.url or source_url

            for item in year_links:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                year_url = item.get("url", "")
                title_hint = item.get("title", "")

                if not year_url:
                    continue

                try:
                    print(f"Visiting year dropdown page: {year_url}")

                    page.goto(year_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                    settle(page, 2500)

                    scan_all_rendered_content(page)
                    click_download_controls_on_detail_page(page, title_hint)

                except BrowserBudgetExceeded:
                    raise
                except Exception as year_error:
                    print(f"Year dropdown page visit error: {year_error}")

            try:
                page.goto(original_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                settle(page, 1000)
            except BrowserBudgetExceeded:
                raise
            except Exception:
                pass

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Year dropdown phase error: {e}")
    def visit_year_iframe_pages(page):
        """
        Visit year-based iframe/content pages directly.

        This handles pages like Protasco where the visible AGM page embeds
        documents from an iframe such as:
        https://ir2.chartnexus.com/protasco/investor-relations/general-meeting-2026.php

        Important:
        - Do not visit outer /agm/YYYY/ pages here.
        - Visit only content iframe URLs such as general-meeting-YYYY.php.
        """

        try:
            iframe_year_links = []
            seen_iframe_urls = set()

            try:
                frames = page.frames
            except BrowserBudgetExceeded:
                raise
            except Exception:
                frames = []

            for frame in frames:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                try:
                    frame_url = frame.url or ""

                    if not frame_url:
                        continue

                    frame_url_lower = frame_url.lower()

                    if "about:blank" in frame_url_lower:
                        continue

                    if "cloudflare.com" in frame_url_lower:
                        continue

                    # Skip outer AGM pages like:
                    # https://www.protasco.com.my/agm/2026/
                    # This function should only handle embedded content frames.
                    if "/agm/" in frame_url_lower and "general-meeting" not in frame_url_lower:
                        continue

                    # Only process useful content iframe URLs.
                    # Example:
                    # https://ir2.chartnexus.com/protasco/investor-relations/general-meeting-2026.php
                    if not any(
                        marker in frame_url_lower
                        for marker in [
                            "general-meeting",
                            "annual-general-meeting",
                            "agm",
                            "annual-report",
                            "reports",
                            "results"
                        ]
                    ):
                        continue

                    if not re.search(r"20\d{2}", frame_url_lower):
                        continue

                    year_match = re.search(r"20\d{2}", frame_url_lower)

                    if not year_match:
                        continue

                    current_year = int(year_match.group(0))

                    for year in range(current_year, current_year - 11, -1):
                        if time.monotonic() > browser_deadline:
                            raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                        generated_frame_url = re.sub(
                            r"20\d{2}",
                            str(year),
                            frame_url,
                            count=1,
                            flags=re.IGNORECASE
                        )

                        generated_frame_url_lower = generated_frame_url.lower()

                        # Keep only content frame style URLs.
                        if "/agm/" in generated_frame_url_lower and "general-meeting" not in generated_frame_url_lower:
                            continue

                        if "cloudflare.com" in generated_frame_url_lower:
                            continue

                        key = normalize_url_key(generated_frame_url)

                        if key in seen_iframe_urls:
                            continue

                        seen_iframe_urls.add(key)

                        iframe_year_links.append({
                            "url": generated_frame_url,
                            "title": f"Year iframe {year}"
                        })

                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    continue

            print(f"Year iframe URLs discovered: {len(iframe_year_links)}")

            for item in iframe_year_links[:10]:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                print(f"Year iframe candidate: {item.get('url')}")

            if not iframe_year_links:
                return

            original_url = page.url or source_url

            for item in iframe_year_links[:12]:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                iframe_url = item.get("url", "")
                title_hint = item.get("title", "")

                if not iframe_url:
                    continue

                try:
                    print(f"Visiting year iframe page: {iframe_url}")

                    page.goto(iframe_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                    settle(page, 2500)

                    scan_all_rendered_content(page)
                    click_download_controls_on_detail_page(page, title_hint)

                except BrowserBudgetExceeded:
                    raise
                except Exception as iframe_error:
                    print(f"Year iframe page visit error: {iframe_error}")

            try:
                page.goto(original_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                settle(page, 1000)
            except BrowserBudgetExceeded:
                raise
            except Exception:
                pass

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Year iframe phase error: {e}")        
    def collect_report_detail_links(page):
        """
        Collect report/detail page links from rendered page.

        Handles pages where report cards/rows open an intermediate viewer/detail page,
        and the PDF is available only after clicking/opening documents on that detail page.

        This version:
        - skips pure same-page anchors
        - avoids over-skipping useful links because of broad nav/header parent classes
        - prioritizes RIL-style annual report pages
        - prioritizes AGM/general meeting/detail pages
        """

        detail_links = []
        seen_detail_urls = set()

        try:
            html_content = page.content()
            page_soup = BeautifulSoup(html_content, "html.parser")

            for link in page_soup.find_all("a"):
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                href = link.get("href")

                if not href:
                    continue

                href = href.strip()

                # Skip pure same-page anchors
                if href.startswith("#"):
                    continue

                full_url = urljoin(page.url or source_url, href)
                parsed_full = urlparse(full_url)
                parsed_source = urlparse(source_url)

                # Remove fragment for comparison/storage
                full_url_without_fragment = parsed_full._replace(fragment="").geturl()
                full_url_lower = full_url_without_fragment.lower()

                # Skip same page anchor/navigation URLs
                current_page_without_fragment = urlparse(page.url or source_url)._replace(fragment="").geturl()

                if full_url_without_fragment == current_page_without_fragment:
                    continue

                if is_image_or_asset_url(full_url_lower):
                    continue

                # Direct documents are already handled elsewhere.
                if is_document_link(full_url_lower):
                    continue

                link_text = normalize_text(link.get_text(" ", strip=True))

                parent_text_candidates = []

                for parent_name in ["tr", "li", "article", "section", "div"]:
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    parent = link.find_parent(parent_name)

                    if parent:
                        parent_text = normalize_text(parent.get_text(" ", strip=True))

                        if parent_text:
                            parent_text_candidates.append(parent_text)

                parent_text = " ".join(parent_text_candidates[:3])

                combined_text = normalize_text(f"{link_text} {parent_text} {full_url_without_fragment}")

                keyword_hit = False

                try:
                    keyword_hit = bool(
                        re.search(REPORT_CARD_KEYWORD_REGEX, combined_text, flags=re.IGNORECASE)
                    )
                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    keyword_hit = False

                year_hit = bool(
                    re.search(
                        r"\b20\d{2}([-/]\d{2})?\b",
                        combined_text,
                        flags=re.IGNORECASE
                    )
                )

                path_hit = any(
                    marker in full_url_lower
                    for marker in [
                        "/sustainability-reports/",
                        "/annual-reports/",
                        "/annual-report/",
                        "/reports/",
                        "/report-",
                        "sustainability-report",
                        "annual-report",
                        "online-annual-report",

                        # AGM / general meeting detail pages
                        "general-meeting",
                        "annual-general-meeting",
                        "agm",
                        "meeting-"
                    ]
                )

                # RIL-style annual report URL:
                # https://www.ril.com/ar2024-25/index.html
                ril_style_ar_hit = bool(
                    re.search(
                        r"/ar20\d{2}[-/]\d{2}/",
                        full_url_lower,
                        flags=re.IGNORECASE
                    )
                )

                # Electrolux-style meeting URL:
                # /annual-general-meeting-2026/
                meeting_style_hit = bool(
                    re.search(
                        r"(annual-)?general-meeting[-/]?20\d{2}",
                        full_url_lower,
                        flags=re.IGNORECASE
                    )
                )

                same_domain = parsed_full.netloc == parsed_source.netloc

                if not same_domain:
                    continue

                # Safe skip for obvious header/nav/footer links.
                # Important: do NOT skip RIL-style or meeting-style links even if parent contains nav/menu text.
                if not ril_style_ar_hit and not meeting_style_hit:
                    skip_area = False

                    closest_bad_parent = link.find_parent(["header", "nav", "footer"])

                    if closest_bad_parent:
                        skip_area = True

                    if not skip_area:
                        for parent in link.parents:
                            if time.monotonic() > browser_deadline:
                                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                            try:
                                parent_id = parent.get("id", "")
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                parent_id = ""

                            try:
                                parent_class_list = parent.get("class", [])
                            except BrowserBudgetExceeded:
                                raise
                            except Exception:
                                parent_class_list = []

                            if isinstance(parent_class_list, str):
                                parent_class_list = parent_class_list.split()

                            parent_tokens = set()

                            if parent_id:
                                parent_tokens.add(parent_id.lower())

                            for cls in parent_class_list:
                                if time.monotonic() > browser_deadline:
                                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                parent_tokens.add(str(cls).lower())

                            # Use token-level check, not broad substring check.
                            bad_tokens = {
                                "header",
                                "footer",
                                "cookie",
                                "search",
                                "breadcrumb",
                                "language",
                                "social"
                            }

                            if parent_tokens.intersection(bad_tokens):
                                skip_area = True
                                break

                    if skip_area:
                        continue

                if keyword_hit or path_hit or ril_style_ar_hit or meeting_style_hit or (year_hit and keyword_hit):
                    key = normalize_url_key(full_url_without_fragment)

                    if key not in seen_detail_urls:
                        seen_detail_urls.add(key)

                        title_hint = (
                            link_text
                            or parent_text
                            or clean_title_from_url(full_url_without_fragment)
                            or "Unknown Title"
                        )

                        priority = 0

                        if ril_style_ar_hit:
                            priority += 150

                        if meeting_style_hit:
                            priority += 140

                        if any(x in full_url_lower for x in ["annual-general-meeting", "general-meeting", "agm"]):
                            priority += 120

                        if path_hit:
                            priority += 70

                        if keyword_hit:
                            priority += 50

                        if year_hit:
                            priority += 30

                        # Prefer detail-looking URLs
                        if full_url_lower.endswith("/") and full_url_lower.count("/") >= 4:
                            priority += 10

                        # Penalize broad category/navigation pages, but do not kill them completely
                        if any(
                            x in full_url_lower
                            for x in [
                                "/our-company/",
                                "/our-business/",
                                "/investors/",
                                "/sustainability/",
                                "/news",
                                "/careers",
                                "/contact"
                            ]
                        ):
                            priority -= 40

                        detail_links.append({
                            "url": full_url_without_fragment,
                            "title": title_hint,
                            "priority": priority
                        })

            detail_links.sort(key=lambda x: x.get("priority", 0), reverse=True)

            print(f"Report detail pages discovered: {len(detail_links)}")

            for detail in detail_links[:10]:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                print(f"Report detail candidate: {detail.get('url')} priority={detail.get('priority')}")

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Report detail link collection error: {e}")

        return detail_links[:15]

    def click_download_controls_on_detail_page(page, title_hint=""):
        """
        On a report detail/viewer page, click download-like controls/icons
        and capture the final PDF/download URL.
        """

        try:
            scan_all_rendered_content(page)
            download_selector = (
                "a[download], "
                "a[href*='.pdf'], "
                "a[href*='.ashx'], "
                "a[href*='/media/'], "
                "a[href*='/download'], "
                "a[href*='/downloads/'], "
                "a[href*='/files/'], "
                "button[aria-label*='download' i], "
                "a[aria-label*='download' i], "
                "button[title*='download' i], "
                "a[title*='download' i], "
                "[class*='download'], "
                "[class*='Download']"
            )

            download_controls = page.locator(download_selector)

            count = min(download_controls.count(), 100)
            if download_controls.count() > 100:
                add_issue(source_url, "BROWSER_CAPTURE_LIMIT", error_message="More than 100 download_controls; source-specific review needed")

            print(f"Download controls found on detail page: {count}")

            for i in range(count):
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                try:
                    element = download_controls.nth(i)
                    control_title = extract_title_from_playwright_element(element)

                    before_url = page.url
                    captured_url = ""

                    try:
                        element.scroll_into_view_if_needed(timeout=3000)
                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        pass

                    try:
                        href_value = element.get_attribute("href", timeout=1000)

                        if href_value:
                            possible_url = urljoin(page.url or source_url, href_value)

                            if is_click_document_candidate(possible_url):
                                captured_url = possible_url

                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        pass

                    if not captured_url:
                        captured_url = click_once(page, element)

                    if captured_url:
                        add_doc_from_url(captured_url, control_title)

                    scan_all_rendered_content(page)

                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    continue

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Download control click error on detail page: {e}")

    def visit_report_detail_pages(page):
        """
        Visit report detail pages discovered from the main page,
        then click download controls/icons on each detail page.
        """

        try:
            detail_links = collect_report_detail_links(page)

            if not detail_links:
                return

            original_url = page.url or source_url

            for detail in detail_links:
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                detail_url = detail.get("url", "")
                title_hint = detail.get("title", "")

                if not detail_url:
                    continue

                try:
                    print(f"Visiting report detail page: {detail_url}")

                    page.goto(detail_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                    settle(page, 2500)

                    click_download_controls_on_detail_page(page, title_hint)

                except BrowserBudgetExceeded:
                    raise
                except Exception as detail_error:
                    print(f"Report detail page visit error: {detail_error}")

            try:
                page.goto(original_url, wait_until="domcontentloaded", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                settle(page, 1000)
            except BrowserBudgetExceeded:
                raise
            except Exception:
                pass

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Report detail page phase error: {e}")

    def interact_with_hash_fragments(page):
        hash_fragments = get_hash_fragments(source_url)

        if not hash_fragments:
            return

        print(f"Hash fragments found: {hash_fragments}")

        for fragment in hash_fragments:
            if time.monotonic() > browser_deadline:
                raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
            raw_fragment = fragment["raw"]
            text_fragment = fragment["text"]

            try:
                clicked = page.evaluate(
                    """
                    data => {
                        const raw = data.raw;
                        const text = data.text.toLowerCase();

                        function clean(t) {
                            return (t || "").replace(/\\s+/g, " ").trim().toLowerCase();
                        }

                        const candidates = Array.from(document.querySelectorAll(
                            "a, button, [role='button'], [aria-expanded], [data-toggle], [data-bs-toggle], li, div, span"
                        ));

                        for (const el of candidates) {
                            const id = (el.getAttribute("id") || "").trim();
                            const href = (el.getAttribute("href") || "").trim();
                            const dataTarget = (el.getAttribute("data-target") || "").trim();
                            const dataBsTarget = (el.getAttribute("data-bs-target") || "").trim();
                            const label = clean(el.innerText);

                            if (label.length > 120) continue;

                            if (id === raw || href === "#" + raw || dataTarget === "#" + raw || dataBsTarget === "#" + raw || label.includes(text)) {
                                try {
                                    el.scrollIntoView({block: "center", inline: "center"});
                                } catch(e) {}

                                try {
                                    el.click();
                                    return true;
                                } catch(e) {
                                    return false;
                                }
                            }
                        }

                        return false;
                    }
                    """,
                    {
                        "raw": raw_fragment,
                        "text": text_fragment
                    }
                )

                print(f"Hash interaction for '{text_fragment}': {clicked}")

                settle(page, 1200)
                scan_all_rendered_content(page)

            except BrowserBudgetExceeded:
                raise
            except Exception as e:
                print(f"Hash interaction error for {text_fragment}: {e}")

    def click_report_card_controls(page):
        """
        Click report-like cards/tiles that may open PDFs or trigger downloads.

        Keywords are loaded from report_keywords.csv.
        """

        try:
            report_card_selector = (
                "a, button, [role='button'], [onclick], .card"
            )

            report_cards = page.locator(report_card_selector).filter(
                has_text=re.compile(
                    REPORT_CARD_KEYWORD_REGEX + r"|20\d{2}",
                    re.IGNORECASE
                )
            )

            count = min(report_cards.count(), 100)
            if report_cards.count() > 100:
                add_issue(source_url, "BROWSER_CAPTURE_LIMIT", error_message="More than 100 report_cards; source-specific review needed")

            print(f"Report-card fallback controls found: {count}")

            for i in range(count):
                if time.monotonic() > browser_deadline:
                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                try:
                    element = report_cards.nth(i)
                    if element.evaluate("el => !!el.closest('nav, header, footer, [role=navigation]')"):
                        continue

                    title = extract_title_from_playwright_element(element)

                    before_url = page.url
                    captured_url = ""

                    try:
                        element.scroll_into_view_if_needed(timeout=3000)
                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        pass

                    href = element.get_attribute("href")
                    if href and is_document_link(href):
                        add_doc_from_url(urljoin(page.url, href), title)
                        continue
                    captured_url = click_once(page, element)

                    if captured_url:
                        add_doc_from_url(captured_url, title)

                    scan_all_rendered_content(page)

                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    continue

        except BrowserBudgetExceeded:
            raise
        except Exception as e:
            print(f"Report-card click phase error: {e}")

    def is_expandable_element(element):
        try:
            return element.evaluate(
                """
                el => {
                    const text = (el.innerText || "").replace(/\\s+/g, " ").trim();
                    const cls = (el.className || "").toString().toLowerCase();
                    const href = (el.getAttribute("href") || "").trim();

                    if (el.closest("nav, header, footer, [role=navigation]")) return false;
                    if (/cookie|consent|language|country|search|menu/i.test(text + " " + (el.getAttribute("aria-label") || ""))) return false;

                    if (text.length > 80) return false;

                    if (el.hasAttribute("aria-expanded")) return true;
                    if (el.hasAttribute("data-toggle")) return true;
                    if (el.hasAttribute("data-bs-toggle")) return true;
                    if (el.hasAttribute("onclick")) return true;
                    if (href.startsWith("#")) return true;

                    if (cls.includes("dropdown")) return true;
                    if (cls.includes("accordion")) return true;
                    if (cls.includes("collapse")) return true;
                    if (cls.includes("tab")) return true;
                    if (cls.includes("nav")) return true;
                    if (cls.includes("card")) return true;
                    if (cls.includes("menu")) return true;
                    if (cls.includes("toggle")) return true;

                    return false;
                }
                """
            )
        except BrowserBudgetExceeded:
            raise
        except Exception:
            return False

    try:
        with shared_browser() as browser:

            context = browser.new_context(
                user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                           "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
                viewport={"width": 1920, "height": 1080},
                ignore_https_errors=False
            )

            context.route("**/*", lambda route: route.abort() if route.request.resource_type in
                          {"image", "font", "media"} else route.continue_())
            page = context.new_page()

            def handle_response(response):
                try:
                    response_url = response.url

                    content_type = response.headers.get("content-type", "").lower()
                    disposition = response.headers.get("content-disposition", "").lower()
                    if response.ok and ("application/pdf" in content_type or ".pdf" in disposition):
                        add_doc_from_url(response_url, "", confirmed_pdf=True)
                    elif response.ok and "json" in content_type:
                        length = response.headers.get("content-length")
                        if length and int(length) <= 2 * 1024 * 1024:
                            body = response.text()
                            try:
                                payload = json.loads(body)
                            except ValueError:
                                payload = None
                            for href, title in publisher_json_titles(payload):
                                add_doc_from_url(urljoin(response_url, href), title, title_source="publisher_list")
                            for value in embedded_pdf_links(body):
                                if time.monotonic() > browser_deadline:
                                    raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                                add_doc_from_url(urljoin(response_url, value))
                except BrowserBudgetExceeded:
                    raise
                except Exception:
                    pass

            context.on("response", handle_response)

            try:
                navigation = page.goto(source_url, wait_until="domcontentloaded", timeout=min(15000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                if navigation is not None and navigation.status in (404, 410):
                    add_issue(source_url, "BROWSER_HTTP_NOT_FOUND", status_code=navigation.status,
                              error_message="Browser returned 404/410; no expansion or click retries")
                    return fallback_docs
            except BrowserBudgetExceeded:
                raise
            except Exception as e:
                print(f"Browser goto domcontentloaded error: {e}")

                try:
                    page.goto(source_url, wait_until="load", timeout=min(30000, max(1000, int((browser_deadline-time.monotonic())*1000))))
                except BrowserBudgetExceeded:
                    raise
                except Exception as e2:
                    print(f"Browser goto load error: {e2}")
                    context.close()
                    return fallback_docs

            settle(page, 2500)

            scan_all_rendered_content(page)
            scroll_collect(page, scan_all_rendered_content,
                lambda message: add_issue(source_url, "BROWSER_CAPTURE_INCOMPLETE", error_message=message), browser_deadline)
            paginate_browser(page, scan_all_rendered_content,
                lambda message: add_issue(source_url, "BROWSER_CAPTURE_INCOMPLETE", error_message=message))

            interact_with_hash_fragments(page)
            interact_with_year_dropdowns(page)

            visit_report_detail_pages(page)

            click_report_card_controls(page)

            try:
                expander_selector = (
                    "a[href^='#'], "
                    "button, "
                    "[role='button'], "
                    "[aria-expanded], "
                    "[data-toggle], "
                    "[data-bs-toggle], "
                    ".dropdown-toggle, "
                    ".accordion-button, "
                    ".nav-link, "
                    ".tab, "
                    ".card, "
                    "[role=tab]"
                )

                expandable_candidates = page.locator(expander_selector)

                total_expandables = expandable_candidates.count()
                max_expandable_clicks = min(total_expandables, 100)
                if total_expandables > 100:
                    add_issue(source_url, "BROWSER_CAPTURE_LIMIT", error_message=f"{total_expandables} expandable controls; inspected 100")

                print(f"Expandable candidates found: {total_expandables}")
                print(f"Expandable candidates to try: {max_expandable_clicks}")

                clicked_expanders = 0

                for i in range(max_expandable_clicks):
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    try:
                        element = expandable_candidates.nth(i)

                        if not is_expandable_element(element):
                            continue

                        element.scroll_into_view_if_needed(timeout=3000)
                        element.click(timeout=3000, force=True)
                        clicked_expanders += 1

                        settle(page, 1000)

                        scan_all_rendered_content(page)

                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        continue

                print(f"Expandable controls clicked: {clicked_expanders}")

            except BrowserBudgetExceeded:
                raise
            except Exception as e:
                print(f"Expandable click phase error: {e}")

            try:
                clickable = page.locator(
                    "a, button, [role='button'], .btn, .button"
                ).filter(
                    has_text=re.compile(
                        r"(view|download|pdf|open|report|annual|sustainability|disclosure|polic|charter|governance|code\s+of\s+conduct|esg)",
                        re.IGNORECASE
                    )
                )

                count = min(clickable.count(), 100)
                if clickable.count() > 100:
                    add_issue(source_url, "BROWSER_CAPTURE_LIMIT", error_message="More than 100 clickable; source-specific review needed")

                print(f"Clickable fallback controls found: {count}")

                for i in range(count):
                    if time.monotonic() > browser_deadline:
                        raise BrowserBudgetExceeded("Browser source time budget exceeded; capture may be incomplete")
                    try:
                        element = clickable.nth(i)
                        if element.evaluate("el => !!el.closest('nav, header, footer, [role=navigation]')"):
                            continue
                        title = extract_title_from_playwright_element(element)

                        before_url = page.url
                        captured_url = ""

                        href = element.get_attribute("href")
                        if href and is_document_link(href):
                            add_doc_from_url(urljoin(page.url, href), title)
                            continue
                        captured_url = click_once(page, element)

                        if captured_url:
                            add_doc_from_url(captured_url, title)

                        scan_all_rendered_content(page)

                    except BrowserBudgetExceeded:
                        raise
                    except Exception:
                        continue

            except BrowserBudgetExceeded:
                raise
            except Exception as e:
                print(f"Clickable scan error: {e}")

            context.close()
            source_strategies[source_url] = {
                "browser_required": bool(fallback_docs) or initial_existing_count == 0 or len(issue_rows) > initial_issue_count,
                "checked_at": time.time(),
                "html_fingerprint": source_page_fingerprints.get(source_url, "")
            }

    except Exception as e:
        print(f"Browser fallback error: {e}")
        add_issue(source_url, "BROWSER_CAPTURE_INCOMPLETE", error_message=str(e))
    finally:
        if "context" in locals():
            context.close()

    return fallback_docs


def collect_browser_results():
    """Merge browser discoveries on the collector; only this process changes history."""
    counts = Counter(row["company"] for row in output_data)
    for update in url_status_updates.values():
        counts[update["url"]] = max(counts[update["url"]], update.get("_documents_captured", 0))
    captured_keys = {}
    for row in output_data:
        captured_keys.setdefault(row["company"], set()).add(normalize_url_key(row["document_url"]))
    jobs = list(browser_jobs.values())
    for job in jobs:
        job["existing_keys"].update(captured_keys.get(job["source_url"], set()))
    workers = max(1, int(os.environ.get("BROWSER_WORKERS", "2")))
    seconds = max(1, float(os.environ.get("BROWSER_SOURCE_SECONDS", "30")))
    timings = Path(os.environ.get("BROWSER_TIMINGS_FILE", "browser_timings_" + Path(TARGET_URL_FILE).stem + ".jsonl"))
    timings.write_text("")
    unresolved = {}
    def track_unknown(row, company_field, url_field, title_field, source_field=None):
        if row[title_field] == "Unknown Title":
            key = (row[company_field], normalize_url_key(row[url_field]))
            unresolved.setdefault(key, []).append((row, title_field, source_field))

    for row in output_data:
        track_unknown(row, "company", "document_url", "document_title", "document_title_source")
    for row in link_documents:
        track_unknown(row, "source_url", "document_url", "document_title")
    for row in raw_links:
        track_unknown(row, "company", "url", "text", "title_source")
    recovered = set()
    print(f"BROWSER QUEUE → sources={len(jobs)} workers={workers} hard_limit_seconds={seconds}", flush=True)
    browser_started = time.monotonic()
    for event, job, result in browser_events(jobs, workers=workers, timeout=seconds):
        url = job["source_url"]
        if event == "title":
            key = normalize_url_key(result["document_url"])
            for row, title_field, source_field in unresolved.pop((url, key), ()):
                row[title_field] = result["document_title"]
                if source_field:
                    row[source_field] = result["document_title_source"]
            continue
        if event == "document":
            # Workers dedupe per source; another source may have published this
            # same PDF first, but this page still successfully discovered it.
            counts[url] += 1
            record_link_document(url, result.get("document_title", ""), result["document_url"])
            if LINK_DOCUMENTS_FILE:
                track_unknown(link_documents[-1], "source_url", "document_url", "document_title")
            if mark_document_seen(result["document_url"]):
                output_data.append(result)
                track_unknown(result, "company", "document_url", "document_title", "document_title_source")
                if ENABLE_RAW_LINKS:
                    raw_links.append({"company": url, "text": result["document_title"],
                        "title_source": result.get("document_title_source", "browser_fallback"),
                        "url": result["document_url"]})
                    track_unknown(raw_links[-1], "company", "url", "text", "title_source")
            continue
        issue_rows.extend(result.get("issues", []))
        if result["outcome"] not in ("complete", "incomplete"):
            add_issue(url, "BROWSER_SOURCE_TIMEOUT" if result["outcome"] == "timeout" else "BROWSER_WORKER_ERROR",
                documents_captured=counts[url], error_message=result.get("error") or
                f"Browser {result['outcome']} after {result['seconds']:.2f}s; partial links retained, capture incomplete")
        if counts[url] > 0:
            recovered.add(url)
            record_url_status(url, 200, counts[url])
        else:
            record_url_status(url, url_status_updates.get(normalize_url_key(url), {}).get("latest_status_code", "BROWSER"),
                              0, "BROWSER_CAPTURE_INCOMPLETE" if result["outcome"] != "complete" else "SUCCESS_ZERO_DOCS")
            if result["outcome"] == "complete":
                add_issue(url, "SUCCESS_ZERO_DOCS_AFTER_BROWSER", documents_captured=0,
                          error_message="HTTP and browser completed but found no document links")
        strategy = result.get("strategy")
        if strategy:
            source_strategies[url] = strategy
        else:
            source_strategies[url] = {"browser_required": True, "checked_at": time.time(),
                "html_fingerprint": job.get("fingerprint", "")}
        # Save learned strategies after each source, rather than losing them on job cancellation.
        if RUN_MODE in ("full", "seed"):
            strategy_path = Path(SOURCE_STRATEGY_FILE)
            temporary = strategy_path.with_suffix(".json.tmp")
            temporary.write_text(json.dumps(source_strategies, sort_keys=True, indent=2))
            temporary.replace(strategy_path)
        record = {"source_url": url, "outcome": result["outcome"],
                  "seconds": round(result["seconds"], 3), "browser_documents": result["documents"]}
        with timings.open("a") as stream:
            stream.write(json.dumps(record) + "\n")
        print(f"BROWSER RESULT → {record}", flush=True)
    issue_rows[:] = [row for row in issue_rows if not (
        row["source_url"] in recovered and
        row["issue_type"].startswith(("FETCH_ERROR", "FETCH_FAILED_STATUS", "SUCCESS_ZERO_DOCS")))]
    print(f"PHASE browser_seconds={time.monotonic()-browser_started:.2f} sources={len(jobs)}", flush=True)


def process_source_url(source_url, retry_attempt=False, force_browser_fallback=False, prefetched_response=False):
    """
    Process one source URL.

    retry_attempt=False means first pass.
    retry_attempt=True means retry pass.

    Returns number of documents captured for this source URL.
    """

    print(f"\nChecking: {source_url}")

    start_doc_count = len(output_data)

    try:
        response = fetch_url(source_url) if prefetched_response is False else prefetched_response

        if response is None:
            print("Failed to fetch page")

            docs_captured_for_url = 0

            if should_use_browser_fallback(source_url, force_browser_fallback):
                print("Request failed. Trying browser fallback...")

                seen = set()
                fallback_docs = browser_click_fallback(source_url, seen)

                for doc in fallback_docs:
                    output_data.append(doc)

                    raw_links.append({
                        "company": doc["company"],
                        "text": doc["document_title"],
                        "title_source": doc.get("document_title_source", "browser_fallback"),
                        "url": doc["document_url"]
                    })

                docs_captured_for_url = len(fallback_docs)

            if docs_captured_for_url == 0:
                if not retry_attempt and RETRY_FAILED_URLS:
                    print("Queued for retry: request failed")
                    retry_queue.append({
                        "source_url": source_url,
                        "force_browser_fallback": force_browser_fallback
                    })
                else:
                    add_issue(
                        source_url=source_url,
                        issue_type="FETCH_ERROR_AFTER_RETRY" if retry_attempt else "FETCH_ERROR",
                        status_code="",
                        documents_captured=0,
                        error_message="Request failed / timeout and browser fallback captured 0 documents"
                    )
                    record_url_status(
                        source_url=source_url,
                        status_code="REQUEST_ERROR",
                        documents_captured=docs_captured_for_url,
                        latest_issue="" if docs_captured_for_url > 0 else ("FETCH_ERROR_AFTER_RETRY" if retry_attempt else "FETCH_ERROR")
                    )

            return docs_captured_for_url

        print("Status:", response.status_code)

        if response.status_code in (404, 410):
            browser_jobs.pop(source_url, None)
            add_issue(source_url, "FETCH_FAILED_STATUS", status_code=response.status_code,
                      error_message="URL returned 404/410; browser and retries skipped")
            record_url_status(source_url, response.status_code, 0, "HTTP_NOT_FOUND")
            return 0

        if response.status_code != 200:
            print("Failed to fetch page")

            docs_captured_for_url = 0

            if response.status_code not in (404, 410) and should_use_browser_fallback(source_url, force_browser_fallback):
                print("Non-200 status detected. Trying browser fallback...")

                seen = set()
                fallback_docs = browser_click_fallback(source_url, seen)

                for doc in fallback_docs:
                    output_data.append(doc)

                    raw_links.append({
                        "company": doc["company"],
                        "text": doc["document_title"],
                        "title_source": doc.get("document_title_source", "browser_fallback"),
                        "url": doc["document_url"]
                    })

                docs_captured_for_url = len(fallback_docs)

            if docs_captured_for_url == 0:
                if not retry_attempt and RETRY_FAILED_URLS:
                    print("Queued for retry: non-200 status")
                    retry_queue.append({
                    "source_url": source_url,
                    "force_browser_fallback": force_browser_fallback
                     })
                else:
                    add_issue(
                        source_url=source_url,
                        issue_type="FETCH_FAILED_STATUS_AFTER_RETRY" if retry_attempt else "FETCH_FAILED_STATUS",
                        status_code=response.status_code,
                        documents_captured=0,
                        error_message="Non-200 status code and browser fallback captured 0 documents"
                    )
                    record_url_status(
                        source_url=source_url,
                        status_code=response.status_code,
                        documents_captured=docs_captured_for_url,
                        latest_issue="" if docs_captured_for_url > 0 else ("FETCH_FAILED_STATUS_AFTER_RETRY" if retry_attempt else "FETCH_FAILED_STATUS")
                    )


            return docs_captured_for_url

        source_page_fingerprints[source_url] = hashlib.sha256(response.content).hexdigest()
        soup = BeautifulSoup(response.text, "html.parser")

        seen = set()

        extract_links_from_soup(
            soup=soup,
            base_url=response.url or source_url,
            source_url=source_url,
            seen=seen,
            label="RETRY KEPT" if retry_attempt else "KEPT"
        )
        scan_http_pagination(soup, response.url or source_url, source_url, seen)

        iframe_soups = get_iframe_soups(source_url, soup)

        for iframe_item in iframe_soups:
            iframe_url = iframe_item["iframe_url"]
            iframe_soup = iframe_item["soup"]

            extract_links_from_soup(
                soup=iframe_soup,
                base_url=iframe_url,
                source_url=source_url,
                seen=seen,
                label="RETRY IFRAME KEPT" if retry_attempt else "IFRAME KEPT"
            )
            scan_http_pagination(iframe_soup, iframe_url, source_url, seen)

        # A page can contain valid PDFs already seen on another source this run.
        # Count its discoveries, not only additions to the global deduplicated list.
        docs_captured_for_url = len(seen)

        needs_hash_fallback = source_url_has_hash(source_url)
        needs_report_card_fallback = should_trigger_report_card_fallback(soup, docs_captured_for_url)

        if needs_hash_fallback:
            print("Hash URL detected. Browser fallback may be needed for section-specific documents.")

        if needs_report_card_fallback:
            print("Report-card page detected. Browser fallback may be needed for card-based documents.")

        if (docs_captured_for_url == 0 or needs_hash_fallback or needs_report_card_fallback or force_browser_fallback or source_strategies.get(source_url, {}).get("browser_required", False) or needs_browser_probe(source_url)) and should_use_browser_fallback(source_url, force_browser_fallback):
            fallback_docs = browser_click_fallback(source_url, seen)

            for doc in fallback_docs:
                output_data.append(doc)

                raw_links.append({
                    "company": doc["company"],
                    "text": doc["document_title"],
                    "title_source": doc.get("document_title_source", "browser_fallback"),
                    "url": doc["document_url"]
                })

            docs_captured_for_url = len(seen)

        if docs_captured_for_url == 0 and DEFER_BROWSER and source_url in browser_jobs:
            record_url_status(source_url, response.status_code, 0, "BROWSER_PENDING")
            return 0

        if docs_captured_for_url == 0:
            # A page that loaded fine (200) but has no documents gives the same result on a retry
            # while the browser fallback is on: the browser already looked at it (BROWSER_PENDING
            # above), or the saved strategy says the page has not changed. Failed fetches are
            # still retried, because those can really change.
            if not retry_attempt and RETRY_FAILED_URLS and not ENABLE_BROWSER_FALLBACK:
                print("Queued for retry: zero documents captured")
                retry_queue.append({
                    "source_url": source_url,
                    "force_browser_fallback": force_browser_fallback
                })
            else:
                add_issue(
                    source_url=source_url,
                    issue_type="SUCCESS_ZERO_DOCS_AFTER_RETRY" if retry_attempt else "SUCCESS_ZERO_DOCS",
                    status_code=response.status_code,
                    documents_captured=0,
                    error_message="Page opened successfully but no document links captured"
                )

        record_url_status(
            source_url=source_url,
            status_code=response.status_code,
            documents_captured=docs_captured_for_url,
            latest_issue="" if docs_captured_for_url > 0 else ("SUCCESS_ZERO_DOCS_AFTER_RETRY" if retry_attempt else "SUCCESS_ZERO_DOCS")
        )

        return docs_captured_for_url

    except Exception as e:
        print("Error:", e)

        docs_captured_for_url = 0

        if should_use_browser_fallback(source_url, force_browser_fallback):
            print("Request error detected. Trying browser fallback...")

            seen = set()
            fallback_docs = browser_click_fallback(source_url, seen)

            for doc in fallback_docs:
                output_data.append(doc)

                raw_links.append({
                    "company": doc["company"],
                    "text": doc["document_title"],
                    "title_source": doc.get("document_title_source", "browser_fallback"),
                    "url": doc["document_url"]
                })

            docs_captured_for_url = len(fallback_docs)

        if docs_captured_for_url == 0:
            if not retry_attempt and RETRY_FAILED_URLS:
                print("Queued for retry: exception")
                retry_queue.append({
                "source_url": source_url,
                "force_browser_fallback": force_browser_fallback
                 })
            else:
                add_issue(
                    source_url=source_url,
                    issue_type="FETCH_ERROR_AFTER_RETRY" if retry_attempt else "FETCH_ERROR",
                    status_code="",
                    documents_captured=0,
                    error_message=str(e)
                )
                record_url_status(
                    source_url=source_url,
                    status_code="REQUEST_ERROR",
                    documents_captured=docs_captured_for_url,
                    latest_issue="" if docs_captured_for_url > 0 else ("FETCH_ERROR_AFTER_RETRY" if retry_attempt else "FETCH_ERROR")
                )


        return docs_captured_for_url

def build_output_with_previous_non_target_rows(target_source_urls, current_run_output_rows):
    """
    Build combined output.csv.

    P1 run:
    - removes old P1 rows from output.csv
    - keeps old P2 rows
    - adds fresh P1 rows

    P2 run:
    - removes old P2 rows from output.csv
    - keeps old P1 rows
    - adds fresh P2 rows
    """

    final_rows = []
    seen_document_keys = set()

    target_source_keys = set()

    for source_url in target_source_urls:
        if source_url:
            target_source_keys.add(normalize_url_key(source_url))

    if os.path.exists(OUTPUT_FILE):
        try:
            with open(OUTPUT_FILE, newline="", encoding="utf-8") as old_output_file:
                reader = csv.DictReader(old_output_file)

                for row in reader:
                    company = row.get("company", "")
                    document_url = row.get("document_url", "")

                    if not company or not document_url:
                        continue

                    company_key = normalize_url_key(company)

                    # Skip old rows from current target URL file.
                    # They will be replaced by current run capture.
                    if company_key in target_source_keys:
                        continue

                    document_key = normalize_url_key(document_url)

                    if document_key in seen_document_keys:
                        continue

                    seen_document_keys.add(document_key)

                    final_rows.append({
                        "company": company,
                        "document_title": row.get("document_title", "Unknown Title"),
                        "document_title_source": row.get("document_title_source", "previous_output_preserved"),
                        "document_url": document_url
                    })

        except Exception as e:
            print(f"Previous non-target output preserve error: {e}")

    for row in current_run_output_rows:
        document_url = row.get("document_url", "")

        if not document_url:
            continue

        document_key = normalize_url_key(document_url)

        if document_key in seen_document_keys:
            continue

        seen_document_keys.add(document_key)

        final_rows.append({
            "company": row.get("company", ""),
            "document_title": row.get("document_title", "Unknown Title"),
            "document_title_source": row.get("document_title_source", "unknown"),
            "document_url": document_url
        })

    print(f"OUTPUT MERGE COMPLETE → final output rows: {len(final_rows)}")

    return final_rows

if __name__ == "__main__":
    DEFER_BROWSER = True
    run_started = time.monotonic()
    # MAIN SCRAPER

    known_document_urls, known_source_urls = load_known_documents()
    known_document_urls_before_run = set(known_document_urls)
    known_source_urls_before_run = set(known_source_urls)
    document_canonical_keys = {}  # Legacy canonical files are not used by exact-link diff.
    document_canonical_keys_before_run = dict(document_canonical_keys)

    previous_output_by_company = load_previous_output_by_company()
    target_source_urls = []

    total_urls_processed = 0

    if not os.path.exists(TARGET_URL_FILE):
        raise FileNotFoundError(f"URL file not found: {TARGET_URL_FILE}")

    with open(TARGET_URL_FILE, newline="", encoding="utf-8") as file:
        sources = [parse_source_url(row["source_url"]) for row in csv.DictReader(file) if row.get("source_url", "").strip()]
    sources = list({item["source_url"]: item for item in sources}.values())
    for item, response in prefetched(sources, fetch_url, workers=int(os.environ.get("HTTP_WORKERS", "8"))):
        source_url = item["source_url"]
        target_source_urls.append(source_url)
        total_urls_processed += 1
        process_source_url(source_url, force_browser_fallback=item["force_browser_fallback"],
                           prefetched_response=response)


    # RETRY FAILED URLS ONCE AFTER FIRST PASS

    if RETRY_FAILED_URLS and retry_queue:
        unique_retry_items = []
        seen_retry_urls = set()

        for retry_item in retry_queue:
            retry_url = retry_item["source_url"]

            if retry_url not in seen_retry_urls:
                seen_retry_urls.add(retry_url)
                unique_retry_items.append(retry_item)

        print(f"\nRetry queue found: {len(unique_retry_items)} URLs")
        # Wait RETRY_SLEEP_SECONDS after the LAST failure, but do not wait again for time
        # that has already passed while the rest of the first pass was running.
        last_failure_at = max(item.get("queued_at", 0.0) for item in unique_retry_items)
        retry_wait = RETRY_SLEEP_SECONDS - (time.monotonic() - last_failure_at)
        if retry_wait > 0:
            print(f"Waiting {retry_wait:.1f} seconds before retry pass (RETRY_SLEEP_SECONDS={RETRY_SLEEP_SECONDS:g}, counted from the last failure)...")
            time.sleep(retry_wait)
        else:
            print(f"No wait needed: more than {RETRY_SLEEP_SECONDS:g} seconds have passed since the last failure; starting retry pass...")

        for retry_item, retry_response in prefetched(unique_retry_items, fetch_url, workers=int(os.environ.get("HTTP_WORKERS", "8"))):
            retry_url = retry_item["source_url"]
            retry_force_browser_fallback = retry_item.get("force_browser_fallback", False)

            print(f"\nRETRYING: {retry_url}")

            process_source_url(
                retry_url,
                retry_attempt=True,
                force_browser_fallback=retry_force_browser_fallback,
                prefetched_response=retry_response
            )


    print(f"PHASE http_capture_seconds={time.monotonic()-run_started:.2f} sources={total_urls_processed}", flush=True)
    collect_browser_results()

    # Previous output preservation disabled intentionally.
    # output.csv represents combined latest capture for all production URL groups.
    # known_documents.csv remains the permanent history used for diff protection.
    # preserve_previous_output_documents(target_source_urls, previous_output_by_company)


    # DIFF SYSTEM

    existing_diff_urls = set()

    if RUN_MODE == "full" and os.path.exists(DIFF_FILE):
        validate_csv_header(DIFF_FILE, DIFF_FIELDNAMES)

        with open(DIFF_FILE, newline="", encoding="utf-8") as diff_read_file:
            reader = csv.DictReader(diff_read_file)

            for r in reader:
                if "document_url" in r and r["document_url"]:
                    existing_diff_urls.add(normalize_url_key(r["document_url"]))


    new_records = []
    metadata_started = time.monotonic()
    if RUN_MODE == "full":
        candidates = [row for row in output_data
            if normalize_url_key(row.get("company", "")) in known_source_urls_before_run
            and normalize_url_key(row.get("document_url", "")) not in known_document_urls_before_run
            and normalize_url_key(row.get("document_url", "")) not in existing_diff_urls]
        if not ENABLE_PDF_METADATA_DIFF_FILTER:
            # Filter switched off: every unseen document of a known source goes to the diff,
            # and no PDF metadata is requested.
            for row in candidates:
                url = row["document_url"]
                key = normalize_url_key(url)
                if key not in existing_diff_urls:
                    new_records.append({"date": current_date, "company": row["company"],
                        "document_title": row.get("document_title", "Unknown Title"),
                        "document_url": url})
                    existing_diff_urls.add(key)
                log_diff_decision(row.get("document_title", ""), url, row["company"],
                                  "ADDED", "metadata_filter_disabled", "pdf_modified_date=not_checked")
            candidates = []
        # Only unseen candidates require metadata requests, with bounded concurrency.
        with ThreadPoolExecutor(max_workers=int(os.environ.get("PDF_METADATA_WORKERS", "4"))) as pool:
            list(pool.map(get_pdf_metadata_date, dict.fromkeys(row["document_url"] for row in candidates)))
        for row in candidates:
            url = row["document_url"]
            key = normalize_url_key(url)
            value = pdf_metadata_date_cache.get(key)
            if recent_modified(value, PDF_METADATA_RECENCY_DAYS):
                if key not in existing_diff_urls:
                    new_records.append({"date": current_date, "company": row["company"],
                        "document_title": row.get("document_title", "Unknown Title"),
                        "document_url": url})
                    existing_diff_urls.add(key)
                reason = "pdf_modified_date_recent"
            else:
                reason = pdf_metadata_status.get(key, "date_unknown") if value is None else "pdf_modified_date_outside_window"
                if value is None:
                    add_issue(row["company"], "PDF_MODIFIED_DATE_UNKNOWN", error_message=f"{reason} | {url}")
            log_diff_decision(row.get("document_title", ""), url, row["company"],
                              "ADDED" if recent_modified(value, PDF_METADATA_RECENCY_DAYS) else "SKIPPED",
                              reason, f"pdf_modified_date={value}")

    print(f"PHASE pdf_metadata_seconds={time.monotonic()-metadata_started:.2f} new_diff={len(new_records)}", flush=True)
    # Update known document queue for seed/full.
    # New source URLs are baselined into known_documents.csv but not added to diff.csv.
    if RUN_MODE in ["full", "seed"]:
        for r in output_data:
            queue_known_document_if_new(r)


    # SAVE output file
    if RUN_MODE == "full":
        final_output_data = build_output_with_previous_non_target_rows(
            target_source_urls=target_source_urls,
            current_run_output_rows=output_data
        )
    else:
        final_output_data = output_data

    with open(OUTPUT_FILE, "w", newline="", encoding="utf-8") as out_file:
        writer = csv.DictWriter(
            out_file,
            fieldnames=[
                "company",
                "document_title",
                "document_title_source",
                "document_url"
            ]
        )
        writer.writeheader()
        writer.writerows(final_output_data)


    # SAVE raw links file
    with open(RAW_FILE, "w", newline="", encoding="utf-8") as raw_file:
        writer = csv.DictWriter(
            raw_file,
            fieldnames=[
                "company",
                "text",
                "title_source",
                "url"
            ]
        )
        writer.writeheader()
        writer.writerows(raw_links)


    # APPEND diff.csv only for full production run
    if RUN_MODE == "full":
        validate_csv_header(DIFF_FILE, DIFF_FIELDNAMES)

        file_exists = os.path.exists(DIFF_FILE)

        for record in new_records:
            extra_keys = set(record.keys()) - set(DIFF_FIELDNAMES)
            missing_keys = set(DIFF_FIELDNAMES) - set(record.keys())

            if extra_keys or missing_keys:
                raise ValueError(
                    f"Diff row format mismatch. "
                    f"Extra keys: {extra_keys}. "
                    f"Missing keys: {missing_keys}. "
                    f"Record: {record}"
                )

        with open(DIFF_FILE, "a", newline="", encoding="utf-8") as diff_file:
            writer = csv.DictWriter(diff_file, fieldnames=DIFF_FIELDNAMES)

            if not file_exists:
                writer.writeheader()

            writer.writerows(new_records)


    # APPEND known_documents.csv for seed/full runs
    append_known_documents()
    save_link_documents()
    if RUN_MODE in ["full", "seed"]:
        save_url_status_file()
        Path(SOURCE_STRATEGY_FILE).write_text(json.dumps(source_strategies, indent=2, sort_keys=True))


    # SAVE capture issues file
    with open(ISSUES_FILE, "w", newline="", encoding="utf-8") as issue_file:
        writer = csv.DictWriter(
            issue_file,
            fieldnames=[
                "date",
                "run_mode",
                "url_file",
                "source_url",
                "issue_type",
                "status_code",
                "documents_captured",
                "error_message"
            ]
        )
        writer.writeheader()
        writer.writerows(issue_rows)


    # APPEND clean run_summary_master.csv
    previous_run_number = 0

    if os.path.exists(RUN_SUMMARY_FILE):
        validate_csv_header(RUN_SUMMARY_FILE, RUN_SUMMARY_FIELDNAMES)

        try:
            with open(RUN_SUMMARY_FILE, newline="", encoding="utf-8") as summary_read:
                reader = csv.DictReader(summary_read)

                for r in reader:
                    try:
                        previous_run_number = max(previous_run_number, int(r.get("run_number", 0)))
                    except Exception:
                        pass
        except Exception:
            previous_run_number = 0

    current_run_number = previous_run_number + 1

    summary_file_exists = os.path.exists(RUN_SUMMARY_FILE)

    summary_row = {
        "run_number": current_run_number,
        "date": current_date,
        "run_mode": RUN_MODE,
        "url_file": TARGET_URL_FILE,
        "total_urls_processed": total_urls_processed,
        "total_documents_captured": len(output_data),
        "new_diff_records": len(new_records),
        "issue_count": len(issue_rows),
        "success_zero_docs_count": sum(1 for x in issue_rows if x["issue_type"].startswith("SUCCESS_ZERO_DOCS")),
        "fetch_failed_status_count": sum(1 for x in issue_rows if x["issue_type"].startswith("FETCH_FAILED_STATUS")),
        "fetch_error_count": sum(1 for x in issue_rows if x["issue_type"].startswith("FETCH_ERROR")),
        "browser_fallback_enabled": ENABLE_BROWSER_FALLBACK,
        "output_file": OUTPUT_FILE,
        "raw_file": RAW_FILE,
        "issues_file": ISSUES_FILE
    }

    extra_keys = set(summary_row.keys()) - set(RUN_SUMMARY_FIELDNAMES)
    missing_keys = set(RUN_SUMMARY_FIELDNAMES) - set(summary_row.keys())

    if extra_keys or missing_keys:
        raise ValueError(
            f"Run summary row format mismatch. "
            f"Extra keys: {extra_keys}. "
            f"Missing keys: {missing_keys}. "
            f"Row: {summary_row}"
        )

    with open(RUN_SUMMARY_FILE, "a", newline="", encoding="utf-8") as summary_file:
        writer = csv.DictWriter(summary_file, fieldnames=RUN_SUMMARY_FIELDNAMES)

        if not summary_file_exists:
            writer.writeheader()

        writer.writerow(summary_row)


    print("\nSCRAPER COMPLETE")
    print(f"Mode={RUN_MODE} sources={total_urls_processed} captured={len(output_data)} new_diff={len(new_records)} issues={len(issue_rows)}")
    if ENABLE_PDF_METADATA_DIFF_FILTER:
        print(f"PDF filter=internal /ModDate only; window={PDF_METADATA_RECENCY_DAYS} days; missing dates excluded and retryable")
    else:
        print("PDF filter=DISABLED (ENABLE_PDF_METADATA_DIFF_FILTER=false); every new document of a known source goes to the diff")
    print(f"Browser fallback={ENABLE_BROWSER_FALLBACK}; source strategies={SOURCE_STRATEGY_FILE}")
    print(f"Output={OUTPUT_FILE}; diff={DIFF_FILE}; issues={ISSUES_FILE}; summary={RUN_SUMMARY_FILE}")
    print(f"Elapsed seconds={time.monotonic() - run_started:.2f}")
