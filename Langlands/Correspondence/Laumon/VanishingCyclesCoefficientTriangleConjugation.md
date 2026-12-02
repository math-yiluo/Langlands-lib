# Conjugating a coefficient comparison of vanishing-cycles triangles

`VanishingCyclesMaps.exists_algebraicChartVanishingTriangle_coeff` starts with the triangle
morphism over `Ω_s` from `VanishingCyclesMaps.IsCoefficientCompatible`. It applies derived
extension of scalars to the source triangle comparison and takes the comparison at the
extended complex on the target. Extension of scalars preserves the identity first component.
The pullback isomorphisms on the first vertices agree as isomorphisms of functors because the
two special-fibre inclusions agree. `app_heq_of_heq` gives the equality at the complex. The
coefficient clause of `NearbyGenericFibreComparisonStatement` supplies the square on the
second components. `Triangle.exists_hom_of_isIso_conj'` constructs the comparison over `Ω_a`
and its commuting square on the third components.
