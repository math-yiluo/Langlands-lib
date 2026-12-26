# Ordinary and stable products of Levi tests on the height domain

This is a passage from invariant to stable representatives for Arthur,
*A stable trace formula III*, §3, pp. 39–41. It uses the geometric basis
conventions of *A stable trace formula I*, §§1 and 5, in the form of
`DistributionBasis.AmbientProducts` and explicit local orbital data.

`actRows` sends a function of local invariant arguments to its linear
combinations with the given finite rows. A finite set of new coordinates
involves only the finite union of the supports of its rows. Apply the
original compact cut to this union. It preserves all requested sums,
and the support and agreement properties of the cut are unchanged.
This proves `HeightDomainCut.actRows`. Thus `HeightDomainProducts.mapRows`
changes the orbital evaluations while retaining the original tests,
product map and cuspidal subspaces.

`invariant_of_germs` gives a criterion for the compact product identity
for the full invariant basis. On the orbital subset use a lift with the
specified measure ratios and its ordinary product formula. For each
remaining index assume a realization by local geometric distributions
and agreement of the prescribed distribution with the resulting germ
functional on the product span. The global compact test lies in this
span, so `HeightGerm.Realization.compact` computes its value. The
identification of the prescribed nonorbital distributions is an input.

Given the invariant compact product identity, `transferred` computes
an extended coordinate $\delta$ by `AmbientProducts.endoscopic`. Its
invariant evaluations are products with local values $z_w$. Contracting
the row gives the product of the local `actRows` values at $\delta_w$.
Local relabeling is allowed when the new labels map to these same
$\delta_w$. `stable` restricts the calculation to the stable subset
of the extended basis. The compact identity extends by compact replacement
for the new coordinates, using the cut above.

`EpsilonData.stableLiftsOfRows` uses the compact identity in the
construction of local lifts from `OrbitalCoordinate`. It takes as inputs
the ordinary and distinguished local quotient realizations with the new
row evaluations and returns `LocalLifts` for the stable forms on the
original product test spaces.
