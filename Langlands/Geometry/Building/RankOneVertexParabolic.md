# Vertex stabilizers of a rank-one building are rank-one parabolic subgroups

Module `Langlands.Geometry.Building.RankOneVertexParabolic`, namespace
`Langlands.Geometry.Building.ParahoricBuildingData.IsBuildingTitsSystem`.

The setting is that of `Langlands.Geometry.Building.TitsChamberCount`: parahoric building data
`P` with the apartment axioms (`hD`) and KP Axiom 4.1.9 for an apartment chamber `Ca` (`hT`),
with Iwahori subgroup `I`. In addition the affine roots carry a rank-one chart `T`
(`AffineRootSystem.RankOneChart`, module `Langlands.Geometry.Building.RankOneChart`), and
`Ca = T.coord⁻¹ (n, n + 1)`. Let `x` be a point with coordinate `n` or `n + 1`, one of the two
vertices of `Ca`. The module states no target proposition.

- `exists_facetZeroStabilizer_eq_singleton`: the stabilizer of the facet of the image of `x`
  in `G(F)^0` is the standard parabolic subgroup `B ⟨s⟩ B = I ∪ IsI` of a single simple
  reflection `s ∈ Sgen`. Proof:
  1. The facet `Fx` of `x` lies in the closure of `Ca` (`buildingFacetClosure_eq_image`,
     `RankOneChart.mem_facetClosure_iff`), so `I ≤ G(F)^0_{Fx}`.
  2. Hence `G(F)^0_{Fx} = B ⟨X⟩ B` for some `X ⊆ Sgen` (`exists_eq_standardParabolic`).
     `X ≠ ∅`, since otherwise `G(F)^0_{Fx} = I` and `Fx` would be the facet of `Ca`, which does
     not contain the image of `x`.
  3. For `s ∈ X`, the subgroup `G_s = B ⟨s⟩ B` lies between `I` and `G(F)^0_{Fx}`. It is
     admissible (`isAdmissibleParabolic_of_le`), so it is the stabilizer of a facet `F'` with
     `Fx ≺ F' ≺ Ca`.
  4. In the chart, a point of `F'` lies in the closure `[n, n + 1]` of `Ca`. If its coordinate
     is an integer, the closure of `F'` is that single point, which must be the image of `x`, so
     `F' = Fx`. Otherwise the point lies in `Ca` and `F'` is the facet of `Ca`.
  5. `F'` is not the facet of `Ca`: a representative of `s` lies in `G_s` but not in `I`. Hence
     `G_s = G(F)^0_{Fx}`.
- `ncard_chambers_apartment_vertex`: there is `m ∈ N(F) ∩ G(F)^0` in `G(F)^0_{Fx}` and not in
  `I` such that, when `[I : I ∩ m I m⁻¹]` is finite, the number of chambers whose closure
  contains the image of `x` is `[I : I ∩ m I m⁻¹] + 1`. Here `m` is a representative of `s`.
  The count is `[G_s : I]` (`ncard_chambers_mem_closure_eq_relIndex`), and
  `IsTitsSystem.relIndex_standardParabolic_singleton` evaluates it.
