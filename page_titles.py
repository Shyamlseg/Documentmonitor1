"""Find PDF links and their publisher-supplied labels in static or rendered HTML."""

from collections import defaultdict
from dataclasses import asdict, dataclass, replace
import re
from urllib.parse import parse_qsl, unquote, urldefrag, urljoin, urlsplit

from lxml import html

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
        proxy = html.Element("a", href=raw)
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
    parser = html.HTMLParser(encoding=encoding, remove_comments=True, no_network=True)
    root = html.document_fromstring(markup, parser=parser)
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
        if cell is not None:
            table = next(cell.iterancestors("table"), None)
            if table is not None:
                if table not in tables:
                    tables[table] = Table(table)
                grid = tables[table]
                if cell in grid.index:
                    names, doc.row_context, doc.column_context = grid.context(cell)
        raw = visible(el)
        result = matched(el, raw, "link_text") if label(raw) else None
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
