# The regular multiplier-one Cartan cover in exponential coordinates

`HarrisNormOneUnitaryCartanCoverStatement` shows that each regular
multiplier-one point is conjugate in the real similitude group to a point
in one of two exponential families. The elliptic family has all angles in
\((-2\pi,2\pi)\). The split family has a positive first coordinate and
all remaining angles in the same interval.

The proof uses `harrisRegularCartanCover` in the reindexed unitary chart.
The chart preserves the placewise characteristic polynomials after reindexing,
so the regularity hypothesis passes to that cover. The inverse chart
pulls the conjugator back into the multiplier-one subgroup, and the proof
passes to its image in the real similitude group. The exponential identities
for the two Cartan generators identify the representatives with the flat
parameter families. For the split family, the parameter equivalence puts
the real coordinate first and sends the other coordinates to the angular
indices.
