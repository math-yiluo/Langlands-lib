# Reflection-stable cuts from the paired columns

In Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §4.3,
pp. 86–88, a fixed matrix determines the block sizes of a stable
parabolic. This module constructs its simple-root cuts from the signed
placement and sums the contributions in the GL complex.

`PairSizes n r` records $r$ positive column sizes $d_i$ with
$2\sum_i d_i\le n$. For a placement into $m$ pairs of rows, order the
rows on the left from the outside inward. `width` sums the $d_i$ assigned
to the rows through the given row, independently of their orientations.
The widths are positive and strictly increasing since every row has a
column pair. Twice each width is at most $n$.

The zero-based cut index is the width minus one. The finset `cuts` is
the union of these indices and their reversals under `roots n`. It is
reflection-stable. Each left index lies at or before its reversal, so
filtering for the smaller endpoints recovers precisely the left indices.
When the last width is $n/2$ the central index is fixed and appears only
once. Consequently the exponent in `GLComplex.trace_cuts` is $m$.

`contribution` assigns one copy of a given complex number to the cut of
each placement. `total` interchanges the finite sums and evaluates the
inner sum at the unique associated cut. `Placement.alternating` then
gives the factor $(-1)^r$.

`GLComplex.standard_sign` applies this identity to the trace of the
original operator on the input representation of a supported GL complex.
It assumes the unsigned trace on each stable cut equals the corresponding
`contribution` at the test in question. It concludes that the alternating
trace through the support degree is $(-1)^r$ times the input trace. The
geometric expansion of each unsigned trace is a separate hypothesis.
