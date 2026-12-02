# Functoriality of the generic-fibre comparison on vanishing cycles

`VanishingCyclesMaps.exists_algebraicChartVanishingTriangle_map` starts with the morphism of
triangles for `Φ(g)` over `Ω_s` given by `VanishingCyclesMaps.IsFunctorial`. The comparisons
from these triangles to the ones over `Ω_a` have identity first components. Their second
square commutes by `nearbyGenericFibreComparison_naturality`.
`exists_chosenCoconeTriangle_hom_conj` conjugates the morphism by these comparisons. Its third
square gives the compatibility of the new morphism with `Φ(g)` and the comparison on
vanishing cycles.

`VanishingCyclesMaps.isGenericCompatible_map` supplies the two triangle comparisons from the
first clause of `IsGenericCompatible` and applies invertibility at the source using
`NearbyGenericFibreComparisonStatement`. This proves the functoriality clause of
`IsGenericCompatible` in `VanishingCycles`.
