# The generic-fibre comparison and specialization

Module `Langlands.Correspondence.Laumon.NearbyGenericFibreSpecialization`. It proves the fourth
part of `NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)): for every
complex `K` on `X^nr`, `chartSpecialization Λ f K` followed by
`nearbyGenericFibreComparison Λ ι f K` is `algebraicChartSpecialization Λ f K`
(`chartSpecialization_comp_nearbyGenericFibreComparison`).

## Proof

Both specialization maps are weil-conjectures `NearbyCyclesModel.twistSpecializationMap`s of
the identifications `Lε^* K ≅ Lj^* L(𝟙)^* K ≅ Lj^* K` given by `ε = j ≫ 𝟙`, on `M_s` and on
`M_a`. The theorem is therefore the case `N = M_s = traitNearbyModel ι f`,
`g = algebraicGenericFibreMap ι f`, `M = M_a = algebraicTraitNearbyModel ι f`,
`φ = algebraicGenericFibreHom ι f`, `p = 𝟙`, `v = I(K)` of
`twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp`
([`NearbyCyclesGenericRestriction`](NearbyCyclesGenericRestriction.md)). The equation of models
is `algebraicTraitNearbyModel_eq` ([`NearbyGenericFibreIso`](NearbyGenericFibreIso.md)), and
`ε_a = g ≫ ε_s` is `algebraicGenericFibreMap_fst_assoc`. All heterogeneous equalities hold by
`HEq.rfl`, and the conclusion follows by `eq_of_heq`.
