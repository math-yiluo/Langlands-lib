# A common interval presentation of overlapping segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentOverlapPresentation`.

`KPCuspidalSegment.OverlapPresentation A B` presents two overlapping segments
in precedence order on one cuspidal line. Coordinates relative to the start
of the union are `0 < offset < cut < length`. The first segment has the
support of the initial interval from `0` to `cut`, and the second has the
support of the terminal interval from `offset` to `length`. Here the intervals
exclude their right endpoints.

`KPCuspidalSegment.Precedes.nonempty_overlapPresentation` constructs the
presentation from the common line in the precedence hypothesis. A nonempty
intersection gives a strict inequality at the touching endpoints. The
presentation identifies the union support by taking the full interval and the
intersection support by taking the initial piece of the second interval up to
`cut`. Splitting either the full interval or the second interval at `cut`
gives the same terminal support. These identities follow by viewing ranked
supports as images of half-open integer intervals.

This is the interval decomposition underlying the overlapping case of
Kaplan–Lapid–Zou, Proposition 7.4, p. 1083. The common-line presentation uses
the precedence convention in §7.1, pp. 1082–1083.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
