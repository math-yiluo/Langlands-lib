import Langlands.Geometry.Building.DepthZero.RankOneOppositeChambersStatement
import Langlands.BruhatTits.MaximalProP.FacetRadicalPreimage
import Langlands.BruhatTits.IntegralModels.FacetLieWeights
import Langlands.GroupScheme.Rational.GeometricBorelMinimalParabolic
import Langlands.GroupScheme.Rational.RankOneMinimalParabolicRadicals

/-!
# Two chambers at a vertex in relative rank one: proof

This module proves `RankOneOppositeChambersPositiveStatement`.

Let `x ≼ C` and `x ≼ C'` with `C ≠ C'` chambers. In the reductive quotient `Ḡ_x` of the facet
`x`, the images `℘_x(C)` and `℘_x(C')` are geometric Borel subgroups, hence minimal parabolic
subgroups, and they are different because the incident facets of `x` correspond injectively to
their parabolic images. The maximal split tori of `Ḡ_x` have rank-one character lattice, since the
integral torus of an apartment presentation of `x` specializes the character lattice of the split
torus `S` of `G` isomorphically and maps onto a maximal split torus of `Ḡ_x`. By
`IsMinimalParabolicSubgroup.range_unipotentRadical_inf_eq_bot_of_finrank_eq_one` the unipotent
radicals of `℘_x(C)` and `℘_x(C')` meet trivially.

Each positive subgroup `P_{C,0+}` is the preimage in `G_x^0(𝒪)` of the residue-field points of the
unipotent radical of `℘_x(C)` (`facetReductiveImage_radicalPreimage`). An element of
`P_{C,0+} ⊓ P_{C',0+}` therefore reduces to the identity of `Ḡ_x(𝓀)`, and the kernel of this
reduction is `P_{x,0+}` (`SpecialFibreQuotientData.ker_parahoricReduction`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

/-- If the split torus of the datum has rank-one character lattice, then the reductive quotient of
every facet has a maximal split torus with rank-one character lattice. -/
theorem KPBuildingDatum.exists_maximalSplitTorus_quotient_finrank_eq_one
    (hD : D.SatisfiesGroupAxioms)
    (hrank : Module.finrank ℤ (characterLattice D.base.S) = 1)
    (x : BuildingFacet D.base.toValuationBuildingData) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of 𝓀[F])))
      (i : T.toGrp ⟶ (D.quotients.quotient x).quotient),
      IsMaximalSplitTorus i ∧ Module.finrank ℤ (characterLattice T) = 1 := by
  obtain ⟨g, Fa, hFa, hFx⟩ := x.property
  change x.val = D.base.translatedApartmentMap g '' Fa at hFx
  have hface : AffineRootSystem.IsFaceOf D.base.affineRoots Fa Fa := by
    obtain ⟨z, rfl⟩ := hFa
    exact ⟨⟨z, rfl⟩, z, rfl, AffineRootSystem.facet_subset_facetClosure _ _⟩
  let T : IntegralTorusData (D.models.facetModels.model x) D.base.S
      (D.base.i ≫ (G.innerIso g).hom) :=
    D.models.torus (BuildingModelIndex.ofFacet x) g Fa hFx
  have hT := hD.reductiveQuotients.facets.common_tori x x
    (facetPrecedes_refl _ x) g Fa Fa hface hFx hFx
  refine ⟨T.specialFibre, _, hT.2.2.2, ?_⟩
  exact (T.characterSpecialization hT.1.1).toIntLinearEquiv.finrank_eq.symm.trans hrank

/-- **Positive subgroups of two incident chambers, relative rank one.** If the split torus of
the datum has rank-one character lattice, then for two distinct chambers `C ≠ C'` having the facet
`x` as a face, `P_{C,0+} ⊓ P_{C',0+} ≤ P_{x,0+}`. -/
theorem KPBuildingDatum.positivePoints_inf_le_of_finrank_eq_one
    (hD : D.SatisfiesGroupAxioms)
    (hrank : Module.finrank ℤ (characterLattice D.base.S) = 1)
    (x C C' : BuildingFacet D.base.toValuationBuildingData)
    (hC : D.base.IsChamber C.val) (hC' : D.base.IsChamber C'.val) (hne : C ≠ C')
    (h : FacetPrecedes D.base.toValuationBuildingData x C)
    (h' : FacetPrecedes D.base.toValuationBuildingData x C') :
    (D.quotients.quotient C).positivePoints ⊓ (D.quotients.quotient C').positivePoints ≤
      (D.quotients.quotient x).positivePoints := by
  let Q := D.quotients.quotient x
  have hQ : Q.IsReductiveQuotient := hD.reductiveQuotients.facets.reductive_quotients x
  have hG : IsConnectedReductive Q.quotient := hQ.2.2
  obtain ⟨T₀, i₀, hi₀, hrank₀⟩ :=
    KPBuildingDatum.exists_maximalSplitTorus_quotient_finrank_eq_one hD hrank x
  let φ := D.models.facetModels.morphism x C h
  let φ' := D.models.facetModels.morphism x C' h'
  have hB : IsMinimalParabolicSubgroup (φ.reductiveImageInclusion Q) :=
    IsGeometricBorelSubgroup.isMinimalParabolicSubgroup
      (reductiveImage_isGeometricBorel_of_isChamber hD x C h hC)
  have hB' : IsMinimalParabolicSubgroup (φ'.reductiveImageInclusion Q) :=
    IsGeometricBorelSubgroup.isMinimalParabolicSubgroup
      (reductiveImage_isGeometricBorel_of_isChamber hD x C' h' hC')
  obtain ⟨U, r, hr⟩ := hB.1.exists_isUnipotentRadical hG
  obtain ⟨U', r', hr'⟩ := hB'.1.exists_isUnipotentRadical hG
  have hrange : SubgroupFunctor.range (φ.reductiveImageInclusion Q) ≠
      SubgroupFunctor.range (φ'.reductiveImageInclusion Q) := by
    intro heq
    have hinj := (hD.reductiveQuotients.facets.parabolic_order x).injective
      (a₁ := ⟨C, h⟩) (a₂ := ⟨C', h'⟩) heq
    exact hne (congrArg Subtype.val hinj)
  have hbot := IsMinimalParabolicSubgroup.range_unipotentRadical_inf_eq_bot_of_finrank_eq_one
    hG hi₀ hrank₀ hB hB' hrange hr hr'
  rw [← facetReductiveImage_radicalPreimage hD x C h U r hr,
    ← facetReductiveImage_radicalPreimage hD x C' h' U' r' hr']
  rintro g ⟨⟨a, ha, rfl⟩, ⟨a', ha', hga⟩⟩
  obtain rfl : a' = a := Subtype.ext hga
  have hmem : Q.parahoricReduction a' ∈
      (SubgroupFunctor.range (r ≫ φ.reductiveImageInclusion Q) ⊓
        SubgroupFunctor.range (r' ≫ φ'.reductiveImageInclusion Q)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of 𝓀[F])))) :=
    Subgroup.mem_inf.mpr ⟨ha, ha'⟩
  rw [hbot, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hmem
  have hker : a' ∈ Q.parahoricReduction.ker := hmem
  rw [Q.ker_parahoricReduction hQ.2.1, Subgroup.mem_subgroupOf] at hker
  exact hker

/-- **Positive subgroups of two chambers at a vertex, relative rank one.** -/
theorem rankOneOppositeChambersPositive : RankOneOppositeChambersPositiveStatement.{u} := by
  intro F _ _ _ _ G _ D hD hrank x C C' y _ hyx hC hC' hne hyC hyC'
  have hAp := hD.affineRootSystem.apartmentAxioms
  exact KPBuildingDatum.positivePoints_inf_le_of_finrank_eq_one hD hrank x C C' hC hC' hne
    ((D.base.facetPrecedes_iff_nonempty_inter_buildingFacetClosure hAp x C).mpr ⟨y, hyx, hyC⟩)
    ((D.base.facetPrecedes_iff_nonempty_inter_buildingFacetClosure hAp x C').mpr
      ⟨y, hyx, hyC'⟩)

end Langlands.Geometry.Building
