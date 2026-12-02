# Arithmetic action and the generic-fibre comparison on vanishing cycles

`VanishingCyclesMaps.exists_algebraicChartVanishingTriangle_act` starts with the triangle
morphism for the action of `σ` over `Ω_s` given by `VanishingCyclesMaps.IsEquivariant`.
The source comparison is the pullback of the comparison of triangles along
`strictChartSpecialGalois`. The target comparison is the original comparison. The first
components are identities, including after pullback. The second components form the square
for the action of `σ` and its lift `τ` from `NearbyGenericFibreComparisonStatement`.
`exists_chosenCoconeTriangle_hom_mapTriangle_conj` gives the conjugated action morphism over
`Ω_a` and the compatibility on the third components.

`VanishingCyclesMaps.isGenericCompatible_act` supplies the comparison of triangles, its
invertibility and the nearby-cycles action square to prove the arithmetic action clause of
`IsGenericCompatible` in `VanishingCycles`.
