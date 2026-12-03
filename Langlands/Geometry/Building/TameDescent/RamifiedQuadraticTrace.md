# The trace-one bound under odd rescaling

`traceOneMuRescale` proves `TraceOneMuRescaleStatement` for two separable
quadratic extensions with normalized ramified quadratic valuations. A
field map between the quadratic fields must commute with the involutions
and multiply finite valuation values by an odd integer \(e\).
The upper trace-one maximum is then \(e\) times the lower maximum.

Write \(\mu,\mu'\) for the two maxima. The image of a trace-one maximizer
has value \(e\mu\), so \(e\mu\le\mu'\). If the inequality were strict, the
difference of the upper maximizer and that image would have trace zero
and value \(e\mu\). The lower trace-zero space also contains an element
of value \(\mu+\tfrac12\), whose image is trace zero of value
\(e\mu+\tfrac e2\). The upper trace-zero parity formula puts both values
in \(\mathbb Z+\tfrac12+\mu'\). Their difference would make \(e\) even.

`correctionDifference_mem_traceZeroDepth` gives the field-level change
of the central coordinate \(v-\lambda u\sigma(u)\) when the maximizing
element \(\lambda\) changes. The difference is trace zero and has value
at least \(2r+\mu\) if \(\omega(u)\ge r\). This follows because the
difference of the maximizers has trace zero and value at least \(\mu\)
and \(u\sigma(u)\) is fixed by the involution with value at least \(2r\).
Thus the coordinate change lies in the central lattice at every
\(s\le 2r\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma
2.8.1(2) and Remark 2.8.2, printed pp. 111–112, give the trace-zero
parity formula. The coordinate formula and the central lattices are
from (C.4.1) and Lemma C.4.2, printed pp. 700–701. The registered source
is `kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Both comparisons follow from these formulas.
