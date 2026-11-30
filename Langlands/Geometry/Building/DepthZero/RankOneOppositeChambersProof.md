# Two chambers at a vertex in relative rank one: proof

Module `Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersProof`, namespace
`Langlands.Geometry.Building`.

This module proves the statement `RankOneOppositeChambersPositiveStatement` of module
`Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersStatement`, at arbitrary
universe `u`, as the theorem `rankOneOppositeChambersPositive`. No premise is added to the
statement.

## Declarations

Throughout, `D : KPBuildingDatum G` is a KP building datum of an affine group scheme `G` over a
nonarchimedean local field `F` with `hD : D.SatisfiesGroupAxioms` and
`hrank : Module.finrank ℤ (characterLattice D.base.S) = 1`. For a building facet `x`, write
`Q_x = D.quotients.quotient x` and `Ḡ_x = Q_x.quotient`, its reductive quotient over the residue
field `𝓀[F]`.

- `KPBuildingDatum.exists_maximalSplitTorus_quotient_finrank_eq_one hD hrank x`: `Ḡ_x` has a
  maximal split torus `i : T ⟶ Ḡ_x` with `Module.finrank ℤ (characterLattice T) = 1`.
- `KPBuildingDatum.positivePoints_inf_le_of_finrank_eq_one`: for building facets `x`, `C`, `C'`
  with `C` and `C'` chambers, `C ≠ C'`, `FacetPrecedes _ x C` and `FacetPrecedes _ x C'`,
  `Q_C.positivePoints ⊓ Q_{C'}.positivePoints ≤ Q_x.positivePoints` in `G(F)`.
- `rankOneOppositeChambersPositive : RankOneOppositeChambersPositiveStatement.{u}`.

The vertex hypothesis `D.base.IsVertex y` of the statement is not used: the inclusion holds for
every facet `x` that is a common face of two distinct chambers.

## Proofs

*A rank-one maximal split torus of `Ḡ_x`.* Present `x` in an apartment as
`D.base.translatedApartmentMap g '' Fa`, and let `T` be the integral torus
`D.models.torus (BuildingModelIndex.ofFacet x) g Fa _` of the model at `x`. The field
`common_tori` of `hD.reductiveQuotients.facets` (Kaletha–Prasad, Axiom 4.1.22(3)), applied to
the incidence `facetPrecedes_refl` of `x` with itself, says that `T` is split and that its
special fibre maps onto a maximal split torus of `Ḡ_x` (`quotientTorusInclusion`). Its character
lattice is isomorphic to that of `D.base.S` by `IntegralTorusData.characterSpecialization`, so it
has rank one. The same presentation is used in the proof of `facetQuotient_isTorus_iff_isChamber`.

*Two chambers on a common face.* Let `℘_x(C)` be the reductive image
`(D.models.facetModels.morphism x C h).reductiveImage Q_x` with its inclusion `j_C` into `Ḡ_x`.

1. `reductiveImage_isGeometricBorel_of_isChamber` shows that `j_C` and `j_{C'}` are geometric
   Borel subgroups, so they are minimal parabolic subgroups
   (`IsGeometricBorelSubgroup.isMinimalParabolicSubgroup`).
2. Their images differ: the map from facets incident to `x` to their parabolic images is
   injective by the field `parabolic_order` (Axiom 4.1.22(5),
   `HasFacetParabolicOrderBijection.injective`), and `C ≠ C'`.
3. `IsParabolicSubgroup.exists_isUnipotentRadical` supplies unipotent radicals
   `r : U ⟶ ℘_x(C)` and `r' : U' ⟶ ℘_x(C')`, and
   `IsMinimalParabolicSubgroup.range_unipotentRadical_inf_eq_bot_of_finrank_eq_one` (module
   `Langlands.GroupScheme.Rational.RankOneMinimalParabolicRadicals`), applied with the torus of
   the previous paragraph, shows that `SubgroupFunctor.range (r ≫ j_C)` and
   `SubgroupFunctor.range (r' ≫ j_{C'})` meet in `⊥`.
4. By `facetReductiveImage_radicalPreimage`, `Q_C.positivePoints` is the image in `G(F)` of the
   elements `a` of `G_x^0(𝒪)` (the integral points of the neutral model at `x`) whose reduction
   `Q_x.parahoricReduction a` lies in the image of the residue-field points of `U` under
   `r ≫ j_C`; likewise for `C'`. Rewriting both
   positive subgroups in this form, an element of the intersection is the image of a single `a`
   (the inclusion of integral points is injective) whose reduction lies in both radicals at the
   identity test scheme, hence is the identity by step 3.
5. `SpecialFibreQuotientData.ker_parahoricReduction`, with the fppf-quotient clause of
   `Q_x.IsReductiveQuotient` (`reductive_quotients`), identifies the kernel of
   `Q_x.parahoricReduction` with `Q_x.positivePoints` restricted to `G_x^0(𝒪)`. So the element
   lies in `Q_x.positivePoints`.

*The statement.* From `y ∈ x.val` and `y ∈ D.base.buildingFacetClosure C`, the facet `x` meets
the closure of `C`, so `FacetPrecedes _ x C` by
`facetPrecedes_iff_nonempty_inter_buildingFacetClosure` (module
`Langlands.Geometry.Building.BuildingFacetClosure`), using the apartment axioms
`hD.affineRootSystem.apartmentAxioms`; likewise for `C'`. The previous result then gives the
conclusion.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`: Axiom 4.1.22, parts (2), (3), (4), (5) and (7),
  through the fields of `FacetAxiomClauses` and the proved results named above. The proof follows
  the derivation recorded in the Markdown of the statement module, with the rank-one structure of
  `Ḡ_x` handled by `RankOneMinimalParabolicRadicals`.
