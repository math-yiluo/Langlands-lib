# Counting chambers through a facet with the Tits system

Module `Langlands.Geometry.Building.TitsChamberCount`, namespace
`Langlands.Geometry.Building.ParahoricBuildingData`.

Let `P` be parahoric building data over a nonarchimedean local field whose reduced building
satisfies the apartment axioms, and let `Ca` be a chamber of the apartment. Assume KP
Axiom 4.1.9 for `Ca` (`P.IsBuildingTitsSystem Ca π Sgen`, module
`Langlands.Geometry.Building.FullValidity.ChamberAxioms`). Write `I` for the Iwahori subgroup
`P.chamberZeroStabilizerIn Ca` and `G(F)^0_F` for `P.facetZeroStabilizer F`. Under the axiom,
`F ↦ G(F)^0_F` is a bijection from the building facets onto the admissible parabolic subgroups
of `G(F)^0`, and the face relation `F ≺ F'` is `G(F)^0_{F'} ≤ G(F)^0_F`. This module reads off
the chambers through a facet in group-theoretic terms, following the parabolic description of
the building of a Tits system (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §1.5 and
Remark 1.5.7). It states no target proposition.

In namespace `IsBuildingTitsSystem`, with `hD` the apartment axioms and `hT` the Tits-system
axiom:

- `isChamber_iff_facetZeroStabilizer`: a building facet `C` is a chamber iff
  `G(F)^0_C = g I g⁻¹` for some `g ∈ G(F)^0`.
  - (⇒) `G(F)^0_C` is parabolic, so it contains some `g I g⁻¹`. That conjugate is an admissible
    parabolic subgroup (`isAdmissibleParabolic_conjugate_borel`), hence the stabilizer of a
    facet `Fd` with `C ≺ Fd`. A chamber has no facet strictly above it
    (`eq_of_isChamber_of_facetPrecedes`), so `Fd = C`.
  - (⇐) choose a chamber `Cc ≻ C` (`exists_isChamber_facetPrecedes`). Its stabilizer is an
    admissible parabolic subgroup contained in `g I g⁻¹`, hence equal to it
    (`eq_conjugate_borel_of_isAdmissible_of_le`). Injectivity of `F ↦ G(F)^0_F` gives `Cc = C`.
- `image_facetZeroStabilizer_chambers`: the stabilizers of the chambers `C ≻ F` are exactly the
  conjugates of `I` contained in `G(F)^0_F` (`borelsBelow I G(F)^0_F`).
- `ncard_chambers_facetPrecedes`: the number of chambers `C ≻ F` equals
  `(borelsBelow I G(F)^0_F).ncard`, because `F ↦ G(F)^0_F` is injective.
- `ncard_chambers_mem_closure`: the number of chambers whose closed facet
  `buildingFacetClosure C` contains a point `y` equals the number of conjugates of `I` in the
  stabilizer of the facet `buildingFacetAt y` of `y`
  (`mem_buildingFacetClosure_iff_facetPrecedes`).
- `ncard_chambers_mem_closure_eq_relIndex`: if that stabilizer contains `I`, the number is the
  index `[G(F)^0_{buildingFacetAt y} : I]` (`IsTitsSystem.ncard_borelsBelow`).
