"""Read the public annual-report list used by Asian Paints' own year selector."""

from dataclasses import dataclass
from urllib.parse import urlencode, urljoin, urlsplit
from lxml import html
from page_titles import Document, compact


@dataclass
class ReportList:
    url: str
    year: str


def asian_paints_list(page_url, markup, encoding=None):
    if urlsplit(page_url).hostname not in {"asianpaints.com", "www.asianpaints.com"}:
        return None
    root = html.document_fromstring(markup, parser=html.HTMLParser(encoding=encoding))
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
