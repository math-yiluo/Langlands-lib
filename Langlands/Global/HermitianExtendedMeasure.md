# Real measures on the unit chart of an extended Hermitian space

For a diagonal block followed by a hyperbolic plane, `realPlaneChart` uses
a free block vector, a skew element and a unit as coordinates. The unit is
the first plane coordinate. The function `hyperbolicLast` recovers the
second plane coordinate from the others and a prescribed level. The chart
is continuous. For symmetric diagonal entries its value lies on that level
by `hyperbolicValue_skew_last`. On a compact subset of the unit patch, the
free coordinate, the skew coordinate and the unit are confined to compact
sets by projection, `hyperbolicSkew` and the open embedding of the units.
This proves compactness of the preimage.

`realPlaneMeasure` pushes the product of the three coordinate measures
through this chart. The pushforward formula followed by two applications
of Fubini identifies integration of an integrable test with
`realPlaneIntegral` for Haar measures. In particular, a continuous test
compactly supported inside the unit patch is integrable there.

`realPlaneMeasureSum` adds the chart measures weighted by the finite mass
of a set $K$ and the nonnegative part of a level multiplicity. Suppose two
measures restrict on the patch to these sums with nonnegative multiplicities
$m_i$ and $a$, respectively. For tests integrable for both measures and
vanishing off the patch, `hasSum_realPlaneDiscrepancy` subtracts the two
expansions from integration against a sum of measures. The coefficients
are `planeFiniteWeight`.

This argument extends `HermitianFrameMeasure` and `HermitianFrameExpansion`
to an arbitrary diagonal block. With finiteness on compact sets, compactly
supported continuous tests suffice for the expansion in
`mass_eq_of_bounded_planeDiscrepancy`. The resulting theorem
`mass_eq_of_realPlaneMeasures` deduces $m_i=a$ from the uniform bound on
modulated dilations under the same rank, involution and finite support
hypotheses as the chart comparison.
