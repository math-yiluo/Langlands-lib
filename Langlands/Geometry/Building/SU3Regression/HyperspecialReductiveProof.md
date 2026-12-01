# The special fibre of `SU_3` at a hyperspecial vertex is reductive

Module `Langlands.Geometry.Building.SU3Regression.HyperspecialReductiveProof`, namespace
`Langlands.Geometry.Building`.

## Content

Let `F` be a non-archimedean local field with residue field `𝓀 = 𝓀[F]` of order `q`, `E/F` a
separable quadratic extension, and `G = HermitianRoot.SchemeModel.groupScheme F E H w hw` the
quasi-split `SU_3` (one middle index). Let `D` be KP building data of `G` satisfying the group
axioms, `x₀` an unramified base point of its apartment (`D.base.IsUnramifiedSU3BasePoint x₀`),
`y` a vertex of the reduced building in the `G(F)`-orbit of `D.base.apartmentMap x₀`, and `x`
the facet containing `y`.

- `su3_isConnectedReductive_of_mem_orbit`: suppose that `q ^ 3 + 1` chambers have `y` in their
  closure and that every chamber `C` has `#Ḡ_C(𝓀) > q − 1`. Then the special fibre
  `(D.models.facetModels.model x).neutral.specialFibre` of the neutral integral model at `x` is
  connected reductive.
- `su3HyperspecialReductive_of_index_order`: `SU3RootGradedIndexStatement` and
  `SU3ChamberQuotientOrderStatement` together imply `SU3HyperspecialReductiveStatement`.
- `su3HyperspecialReductive : SU3HyperspecialReductiveStatement`, the target statement of
  `Langlands.Geometry.Building.SU3Regression.DepthZeroStatements`: when `E/F` is unramified
  (`IsUnramifiedLocalQuadratic F E`), the neutral special fibre at the facet of every vertex in
  the orbit of `x₀` is connected reductive. It is `su3HyperspecialReductive_of_index_order`
  applied to `su3RootGradedIndex` (module
  `Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof`) and
  `su3ChamberQuotientOrder` (module
  `Langlands.Geometry.Building.SU3Regression.ChamberQuotientOrderProof`).

### Mathematical origin

For unramified `E/F` the vertices of the orbit of an unramified base point are the hyperspecial
vertices (KP §3.2(f)), and this is the "if" direction of Kaletha–Prasad, Theorem 9.9.3(1), for `SU_3`: the neutral model at a hyperspecial
vertex has reductive special fibre. The argument is the dimension comparison of KP Proposition
8.4.14, as in the Library's `GL_N` proof
(`Langlands.Geometry.Building.DepthZero.GeneralLinear.VertexReductive`): the neutral special
fibre has dimension `dim G = 8`, and its reductive quotient `Ḡ_x` has dimension at least `8`,
so the unipotent radical is trivial. For `SU_3` the lower bound does not come from counting the
roots of `Ḡ_x`, since the axioms give only the roots `±a, ±2a` of a one-dimensional split
torus. It comes from point counts (`add_le_lieDimension_reductiveQuotient` of
`Langlands.Geometry.Building.DepthZero.RankOneVertexLieDimension`): `q³ + 1` chambers through
`y` force contracting subgroups of dimension at least `3`, and chamber quotients with
`q² − 1 > q − 1` points force a centralizer of dimension at least `2`, so
`dim Ḡ_x ≥ 3 + 2 + 3 = 8`. The point counts use that the centralizer contains the split torus,
so they also separate the cases when `q = 2`.

## Proofs

`su3_isConnectedReductive_of_mem_orbit`. Write `M` for the model at `x`, `Q` for the quotient
data `D.quotients.quotient x` with radical `R_u`, projection and reductive quotient `Ḡ_x`.

1. *Relative roots and the chart.* `su3RelativeRoots` gives a character lattice of rank `1` and
   relative roots `{a, −a, 2a, −2a}`. The base point gives the rank-one chart
   `ValuationBuildingData.unramifiedSU3Chart`, in which `x₀` has coordinate `0` and is therefore
   a vertex: its apartment facet is `{x₀}` (`RankOneChart.facet_eq_singleton`). With `y = g · x₀`
   the facet `x` is the translate of `{x₀}`
   (`ValuationBuildingData.buildingFacetAt_translatedApartmentMap`).
2. *The torus `S̄`.* The axioms attach to this presentation an integral torus `T`
   (`D.models.torus`). By the common-tori clause (`common_tori`, with the model morphism from
   `x` to itself the identity on special fibres by `IntegralModel.Hom.hom_eq`), the special
   fibre of `T` followed by the projection is a maximal split torus `S̄` of `Ḡ_x`, in
   particular a closed split torus. Its character lattice is isomorphic to that of the maximal
   split torus of `D` (`T.characterSpecialization`), so it has rank `1` and
   `Lie.dimension S̄ = 1` (`IsSplitTorus.finrank_characterLattice_eq_lieDimension`).
3. *Roots of `S̄`.* Every relative root `b` vanishes at `x₀` along the affine root
   `D.base.affineOfForm (rootForm b) x₀ 0`, which is an affine root by the definition of an
   unramified base point; so `b` is a derivative root of the facet `{x₀}`. The derivative-root
   clause of the axioms (`derivative_root_data`) identifies the specializations of the
   derivative roots with roots of `S̄` on `Lie(Ḡ_x)`. Hence the specializations of `a` and
   `−a` are roots.
4. *Lie dimensions.* `add_le_lieDimension_reductiveQuotient` with the chart of step 1, the torus
   of step 2, the roots of step 3 and `m = 3` gives `2 · 3 + 2 ≤ Lie.dimension Ḡ_x`. The neutral
   model is smooth, so its special fibre has the Lie dimension of `G`
   (`IntegralModel.lieDimension_specialFibre_eq`), which is `8`
   (`HermitianRoot.SchemeModel.lieDimension_groupScheme_unit` of
   `Langlands.Geometry.Building.SU3Regression.LieDimension`).
5. *The radical is trivial.* If the range of `R_u` were nontrivial, the Lie dimension of the
   quotient would drop below `8`
   (`RelativeRoot.IsFppfQuotient.lieDimension_lt_of_nontrivial_connected_kernel`, applied to the
   smooth connected radical), contradicting step 4. An fppf quotient by the trivial subgroup is
   an isomorphism (`RelativeRoot.IsFppfQuotient.isoOfBot`), so the special fibre is isomorphic
   to the connected reductive `Ḡ_x` (`IsConnectedReductive.of_iso`).

`su3HyperspecialReductive_of_index_order`. Given the statements, fix the data of
`SU3HyperspecialReductiveStatement`. `su3_reducedBuilding_of_index`
(`Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts`), applied to the graded
indices of `SU3RootGradedIndexStatement`, says that in the unramified case a vertex in the
orbit of `x₀` has `q ^ 3 + 1` chambers through it. `SU3ChamberQuotientOrderStatement` says
that every chamber has `#Ḡ_C(𝓀) = q ^ 2 − 1`, which exceeds `q − 1` because `q > 1`. Then
`su3_isConnectedReductive_of_mem_orbit` applies.

`su3HyperspecialReductive` instantiates `su3HyperspecialReductive_of_index_order` with the
proved statements `su3RootGradedIndex` and `su3ChamberQuotientOrder`.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023: §3.2(f), the tree of `SU_3` and its hyperspecial vertices (printed p. 156, PDF
  p. 187); Axiom 4.1.22 (printed pp. 163–164, PDF pp. 194–195); Proposition 8.4.14 (printed
  p. 306, PDF p. 337); Theorem 9.9.3(1) (printed p. 380, PDF p. 411). Literature ID
  `kaletha-prasad-2023-bruhat-tits-new-approach`.
