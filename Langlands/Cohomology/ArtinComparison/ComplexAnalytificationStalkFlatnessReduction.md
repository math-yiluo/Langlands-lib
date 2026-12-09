# Flatness of complex analytification on open and closed subspaces

The algebraic and holomorphic restriction maps on stalks commute with analytification
because restricting a regular function and then evaluating gives the same scalar germ
as evaluating and then composing with the map on complex points.

For a closed immersion with reduced source, the algebraic stalk map is surjective.
The holomorphic stalk map is surjective by extension of analytic function germs.
The analytic Nullstellensatz expresses every germ in the holomorphic kernel as a sum
of holomorphic multiples of algebraic sections in the kernel. Thus the stalk square
is a pushout of rings, and flatness passes to the quotient by base change. This gives
`complexAnalytification_isFlat_of_closedImmersion` conditional on the published
`ClosedImmersionVanishingGermsStatement`.

For an open immersion both restriction maps on stalks are isomorphisms. On the analytic
side the open embedding identifies neighbourhoods at the points and holomorphy can be
checked after pullback. This gives
`complexAnalytification_isFlatAt_iff_of_openImmersion` by invariance of ring-map
flatness under isomorphism.
