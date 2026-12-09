# Reduction of discrete-series existence to the norm-one group

Assume `CompactCentreTemperedStatement`. For an inner-type group `G`,
`DiscreteSeriesSliceReductionStatement` equates existence of an irreducible discrete
series with continuous scalar split-component action to existence of an irreducible
discrete series of its norm-one group. It supplies a Haar measure on the nested
norm-one group `(R.zeroReductive hR).zeroGroup` whose pushforward by `Subtype.val`
is the given Haar measure on `R.zeroGroup`.

The equivalence is the split-component reduction in
`DiscreteSeriesExistenceStatement`. By the product decomposition of
Borel–Wallach (2000), Section 0.3.2, printed p. 5, restriction preserves
irreducibility when the split component acts by scalars, and a representation
of the norm-one group extends with trivial split action. The direct product also
identifies the nested norm-one group with `R.zeroGroup`. The discrete-series
equivalence in `CompactCentreTemperedStatement` applies in both directions
for the matched measures.
