# Positivity of the finite weight in the plane comparison

`HasPositiveTubeMass` pairs `HasTubeMass` with the two conditions needed
for cancellation of the finite weight. Its equality theorem applies
`HasTubeMass.unique` once the weights agree.

For a weighted Gram chart and a finite rectangle with nonzero ambient
measure, `IsWeightedGramChart.positiveTubeMass` proves these conditions.
Finiteness follows directly from the two bounds in `HasFinitePlaneMass`.
For positivity, take the real tube of radius one over the entire parameter
space. The neighborhood identity of the chart implies that this tube
contains a neighborhood of the section at the central parameter. Its Haar
measure is therefore positive. The product with the finite rectangle has
positive ambient measure as well.

Apply the uniform scale from `IsNormalizedPlaneFamily.exists_massScale`
to that product. Both factors of the product of stabilizer and orbit
measures must be nonzero. The stabilizer measure splits by
`IsFrameAdjoint.planeProduct_tube`, and the orbit measure is a product
by the definition of `adelicPlaneFiber`. Hence both finite factors are
nonzero. This argument works even if either real factor is infinite.

`IsWeightedGramChart.congruenceTubeMass` specializes this result using
`HermitianPlaneSlice`. A compact open subgroup has positive ambient Haar
measure and its finite weight is the line-level measure times the measure
of the corresponding orbit.
