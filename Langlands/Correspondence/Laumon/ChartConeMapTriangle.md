# The weakly étale exchange of the specialization cones of two strict charts

Module `Langlands.Correspondence.Laumon.ChartConeMapTriangle`.

Fix a map `u : X₁ ⟶ X₂` over `Spec A` with `hu : u ≫ f₂ = f₁`, weakly étale, the hypothesis
`h : StrictTraitGenericPointsWeaklyEtaleStatement` (proved in the Library by
`strictTraitGenericPointsWeaklyEtale`), and a complex `K` on the strict chart `X₂^nr`. Write `sm` and
`sT` for the maps of special fibres and of strict charts induced by `u`, and
`chartSpecializationCone Λ f h` for the functorial specialization cone of a strict chart (module
`Langlands.Correspondence.Laumon.ChartSpecializationCone`), whose triangle at `K` is
`Li^* K ⟶ Ψ(K) ⟶ Φ'(K) ⟶ Li^* K[1]`.

- `chartMapTriangle Λ ι u hu h K` is the morphism of triangles from `L(sm)^*` of the cone triangle
  of `K` on `X₂^nr` to the cone triangle of `L(sT)^* K` on `X₁^nr`: `FunctorialCone.mapExchangeTriangle`
  (module `Langlands.CategoryTheory.FunctorialConeMapExchange`) of `chartMapExchange` (module
  `Langlands.Correspondence.Laumon.ChartConeMapExchange`).
- `chartMapTriangle_hom₁`: its first component is `pullbackSquareComparison` of the square of
  special fibres `commSq_i` of `traitNearbyModelMap ι u hu`.
- `chartMapTriangle_hom₂`: its second component is the pullback exchange of nearby cycles
  `(traitNearbyModelMap ι u hu).pullbackExchange Λ`.
- `chartMapTriangle_hom₃`: its third component is that of `chartMapExchange`.
- `isIso_chartMapTriangle_hom₃`: the third component is an isomorphism. The first component is an
  isomorphism, the second is one by weil-conjectures's
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_weaklyEtale` (the square of geometric generic
  fibres is cartesian, `isPullback_traitNearbyGenericMap`, and `sT` is weakly étale), and both
  triangles are distinguished, so `isIso₃_of_isIso₁₂` applies.

The first two components are the ones prescribed by `IsLocalFourierChartExchange` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`) for the map of local Fourier charts. The
cone construction is SGA 7 XIII (1.4.2), printed pp. 97–98.
