import Langlands.Geometry.Building.PrasadRationalStatement
import Langlands.Geometry.Building.ApartmentConjugacyFixingIntersectionProof
import Langlands.Geometry.Building.Admissible.StabilizerProof
import Langlands.Geometry.Building.KPSimplyConnectedImageNormal
import Langlands.Geometry.Building.KPParahoricFixerComparison
import Langlands.Geometry.Building.BuildingChamberIncidence
import Langlands.Geometry.Building.ApartmentRootReflections
import Langlands.Geometry.Building.AffineChamberTransitivity
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof

/-! # Connected transport in the rational reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

namespace ParahoricBuildingData

variable (P : ParahoricBuildingData G)

/-- At a rational building point the parahoric has a chart-independent description. -/
theorem isParahoricAt_iff_eq_zero_inf_fixer (ha : P.SatisfiesApartmentAxioms)
    (hz : P.HasZeroFixerGenerators) (y : P.ReducedBuilding) (Q : Subgroup (rationalPoints G)) :
    P.IsParahoricAt y Q ↔ Q = P.zeroSubgroup ⊓ P.fixer y := by
  have unique : ∀ R, P.IsParahoricAt y R → R = P.zeroSubgroup ⊓ P.fixer y := by
    intro R hR
    ext g
    rw [Subgroup.mem_inf, P.mem_fixer]
    exact ⟨IsParahoricAt.mem_zeroSubgroup_and_smul_eq P ha P.isConnectedReductive hR,
      fun h => IsParahoricAt.mem_of_mem_zeroSubgroup P hz P.isConnectedReductive hR h.1 h.2⟩
  refine ⟨unique Q, fun hQ => ?_⟩
  obtain ⟨t, x, hx⟩ := P.exists_smul_apartmentMap y
  have hR := IsParahoricAt.smul P (P.isParahoricAt_apartmentMap x) t
  rw [hx] at hR
  rwa [hQ, ← unique _ hR]

/-- On any specified apartment the action of an element of `G(F)^0` agrees
pointwise with the action of one element in the simply connected derived image. -/
theorem exists_simplyConnectedImage_agree_on_apartment
    {A : Set P.ReducedBuilding} (hA : P.IsApartment A)
    {g : rationalPoints G} (hg : g ∈ P.zeroSubgroup) :
    ∃ c ∈ P.simplyConnectedImage, ∀ y ∈ A, c • y = g • y := by
  obtain ⟨t, rfl⟩ := hA
  have ht : t⁻¹ * g * t ∈ P.zeroSubgroup := by
    simpa only [inv_inv] using
      (P.zeroSubgroup_normal_of_isConnectedReductive P.isConnectedReductive).conj_mem g hg t⁻¹
  obtain ⟨c, hc, z, hz, he⟩ := P.zeroDatum.mem_zeroSubgroup_iff.mp ht
  refine ⟨t * c * t⁻¹,
    (simplyConnectedImage_normal P.zeroDatum.isSimplyConnectedDerivedCover).conj_mem c hc t, ?_⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have hzx := (P.mem_compactStabilizer.mp
    (P.map_centralizerZero_le_compactStabilizer x ⟨z, hz, rfl⟩)).2
  rw [mul_smul, inv_smul_smul, mul_smul]
  apply (MulAction.injective t⁻¹)
  change t⁻¹ • t • c • P.apartmentMap x = t⁻¹ • g • t • P.apartmentMap x
  rw [inv_smul_smul, ← mul_smul, ← mul_smul, ← he, mul_smul, hzx]

end ParahoricBuildingData

namespace KPBuildingDatum

variable (D : KPBuildingDatum G)

/-- Connected integral sections are exactly the intersection of the point
parahorics. Nonemptiness is intrinsic to the model index. -/
theorem neutral_integralPoints_eq_iInf_zero_inf_fixer (hD : D.SatisfiesGroupAxioms)
    (Ω : BuildingModelIndex D.base.toValuationBuildingData) :
    (D.models.model Ω).neutral.integralPoints =
      ⨅ y ∈ Ω.val, D.base.zeroSubgroup ⊓ D.base.fixer y := by
  rw [hD.bruhatTitsGroupSchemes.neutral_points]
  ext g
  simp only [BuildingModelFamily.zeroFixer, Subgroup.mem_inf, Subgroup.mem_iInf,
    KPApartmentData.mem_pointwiseFixer, D.base.mem_fixer]
  constructor
  · exact fun h y hy => ⟨h.2, h.1 y hy⟩
  · intro h
    obtain ⟨y, hy⟩ := BuildingModelIndex.nonempty Ω
    exact ⟨fun x hx => (h x hx).2, (h y hy).1⟩

/-- Transport fixing the whole intersection, including the case of disjoint apartments. -/
theorem exists_simplyConnectedImage_fixing_intersection (hD : D.SatisfiesGroupAxioms)
    {A₁ A₂ : Set D.base.ReducedBuilding} (h₁ : D.base.IsApartment A₁)
    (h₂ : D.base.IsApartment A₂) :
    ∃ g ∈ D.base.simplyConnectedImage, g • A₁ = A₂ ∧
      g ∈ D.base.zeroSubgroup ⊓ D.base.pointwiseFixer (A₁ ∩ A₂) := by
  obtain ⟨g, hg, he, hfix⟩ := apartmentConjugacyFixingIntersection F G D.base
    D.realization D.splitting hD.building hD.boundedSubgroups hD.affineStructure
    hD.affineRootSystem.rootReflections hD.affineRootSystem.apartmentAxioms
    hD.affineRootSystem.compatibleApartmentFacets hD.titsSystem A₁ A₂ h₁ h₂
  obtain ⟨c, hc, hagree⟩ := D.base.exists_simplyConnectedImage_agree_on_apartment h₁ hg
  refine ⟨c, hc, ?_, D.base.zeroDatum.simplyConnectedImage_le_zeroSubgroup hc,
    D.base.apartment.mem_pointwiseFixer.mpr fun y hy =>
      (hagree y hy.1).trans (hfix y hy)⟩
  exact (Set.image_congr hagree).trans he

/-- A nonempty finite subset of one apartment is in the domain of the model family. -/
theorem exists_modelIndex_of_finite_subset_apartment (hD : D.SatisfiesGroupAxioms)
    {A Ω : Set D.base.ReducedBuilding} (hA : D.base.IsApartment A)
    (hfin : Ω.Finite) (hne : Ω.Nonempty) (hsub : Ω ⊆ A) :
    ∃ I : BuildingModelIndex D.base.toValuationBuildingData, I.val = Ω := by
  obtain ⟨t, rfl⟩ := hA
  have hr : Ω ⊆ Set.range (D.base.translatedApartmentMap t) := by
    rwa [D.base.range_translatedApartmentMap]
  have hinj := D.base.translatedApartmentMap_injective
    hD.affineRootSystem.compatibleApartmentFacets.injective t
  have hfa := hfin.preimage hinj.injOn
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx⟩ := hr hy
  exact ⟨⟨Ω, Or.inl ⟨t, _, ⟨x, show D.base.translatedApartmentMap t x ∈ Ω from hx.symm ▸ hy⟩,
    fun f => (hfa.image f).bddAbove, (Set.image_preimage_eq_of_subset hr).symm⟩⟩, rfl⟩

/-- A building chamber contained in the distinguished apartment is represented
by an affine chamber in this very chart. -/
theorem exists_affine_chamber_of_subset_apartmentImage (hD : D.SatisfiesGroupAxioms)
    {C : Set D.base.ReducedBuilding} (hC : D.base.IsChamber C)
    (hsub : C ⊆ D.base.apartmentImage) :
    ∃ X, AffineRootSystem.IsChamber D.base.affineRoots X ∧ C = D.base.apartmentMap '' X := by
  have hf : D.base.IsFacet C := by
    obtain ⟨g, X, hX, he⟩ := hC
    exact ⟨g, X, hX.isFacet, he⟩
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨X, hX, he⟩ :=
    hD.affineRootSystem.compatibleApartmentFacets.exists_isFacet_of_isFacet C hf
      ⟨x, hx, hsub hx⟩
  refine ⟨X, ?_, he⟩
  apply (D.base.isChamber_translatedApartmentMap_image_iff
    hD.affineRootSystem.apartmentAxioms 1 hX).mp
  rwa [show D.base.translatedApartmentMap 1 = D.base.apartmentMap from
    funext D.base.translatedApartmentMap_one, ← he]

/-- In the distinguished apartment the affine Weyl action on chambers lifts to
normalizer elements in the image of the simply connected derived cover. -/
theorem exists_simplyConnectedImage_transport_chambers (hD : D.SatisfiesGroupAxioms)
    {C₁ C₂ : Set D.base.ReducedBuilding} (hc₁ : D.base.IsChamber C₁)
    (hc₂ : D.base.IsChamber C₂) (hs₁ : C₁ ⊆ D.base.apartmentImage)
    (hs₂ : C₂ ⊆ D.base.apartmentImage) :
    ∃ n ∈ D.base.simplyConnectedImage, n • D.base.apartmentImage = D.base.apartmentImage ∧
      n • C₁ = C₂ := by
  obtain ⟨X, hX, rfl⟩ := D.exists_affine_chamber_of_subset_apartmentImage hD hc₁ hs₁
  obtain ⟨Y, hY, rfl⟩ := D.exists_affine_chamber_of_subset_apartmentImage hD hc₂ hs₂
  have ha := hD.affineRootSystem.apartmentAxioms
  obtain ⟨w, hw, -⟩ := affineChamberSimpleTransitivity _ _ _
    ha.isAffineRootSystem_affineRoots X Y hX hY
  have hr := rootRankOneFactorization F G D.base.isConnectedReductive
    D.base.S D.base.i D.base.isMaximalSplitTorus
  obtain ⟨n, hn, hnw⟩ :=
    D.base.affineWeylGroup_le_simplyConnectedNormalizer_map_of_apartment ha hr w.property
  refine ⟨n.val, hn, D.base.normalizerPoints_le_stabilizer_apartmentImage n.property, ?_⟩
  rw [← hw, ← hnw]
  change (fun x => n.val • x) '' (D.base.apartmentMap '' X) = _
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => D.base.normalizer_smul_apartmentMap n x

/-- Strong transitivity on incident pairs in the reduced building, using only
rational points in the image of the simply connected derived cover. -/
theorem exists_simplyConnectedImage_transport_pairs (hD : D.SatisfiesGroupAxioms)
    {A₁ A₂ C₁ C₂ : Set D.base.ReducedBuilding} (h₁ : D.base.IsApartment A₁)
    (h₂ : D.base.IsApartment A₂) (hc₁ : D.base.IsChamber C₁) (hc₂ : D.base.IsChamber C₂)
    (hs₁ : C₁ ⊆ A₁) (hs₂ : C₂ ⊆ A₂) :
    ∃ g ∈ D.base.simplyConnectedImage, g • A₁ = A₂ ∧ g • C₁ = C₂ := by
  have ha := D.base.toValuationBuildingData.isApartment_apartmentImage
  obtain ⟨t₁, ht₁, he₁, -⟩ := D.exists_simplyConnectedImage_fixing_intersection hD h₁ ha
  obtain ⟨t₂, ht₂, he₂, -⟩ := D.exists_simplyConnectedImage_fixing_intersection hD h₂ ha
  have hsub₁ : t₁ • C₁ ⊆ D.base.apartmentImage := he₁ ▸
    (show t₁ • C₁ ⊆ t₁ • A₁ from Set.image_mono hs₁)
  have hsub₂ : t₂ • C₂ ⊆ D.base.apartmentImage := he₂ ▸
    (show t₂ • C₂ ⊆ t₂ • A₂ from Set.image_mono hs₂)
  obtain ⟨n, hn, hna, hnc⟩ := D.exists_simplyConnectedImage_transport_chambers hD
    (ValuationBuildingData.IsChamber.smul _ hc₁ t₁)
    (ValuationBuildingData.IsChamber.smul _ hc₂ t₂) hsub₁ hsub₂
  change n • (t₁ • C₁) = t₂ • C₂ at hnc
  refine ⟨t₂⁻¹ * n * t₁, D.base.simplyConnectedImage.mul_mem
    (D.base.simplyConnectedImage.mul_mem (D.base.simplyConnectedImage.inv_mem ht₂) hn) ht₁,
    ?_, ?_⟩
  · rw [mul_smul, mul_smul, he₁, hna, ← he₂, inv_smul_smul]
  · rw [mul_smul, mul_smul, hnc, inv_smul_smul]

end KPBuildingDatum

/-- Rational connected apartment transport and strong transitivity. -/
theorem prasadRational : PrasadRationalStatement.{u} := by
  intro F _ _ _ _ G _ _hG D hD
  have hp := D.base.isParahoricAt_iff_eq_zero_inf_fixer
    hD.affineRootSystem.apartmentAxioms hD.rootGroupAction.zeroFixerGenerators
  refine ⟨?_, D.neutral_integralPoints_eq_iInf_zero_inf_fixer hD, ?_⟩
  · intro y
    refine ⟨(hp y _).mpr rfl, fun Q => (hp y Q).mp, ?_⟩
    intro g hg
    exact D.base.mem_compactStabilizer.mpr
      ⟨D.base.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hg.1,
        D.base.mem_fixer.mp hg.2⟩
  intro A₁ A₂ h₁ h₂
  have h := D.exists_simplyConnectedImage_fixing_intersection hD h₁ h₂
  refine ⟨h, ?_, fun _ _ => D.exists_simplyConnectedImage_transport_pairs hD h₁ h₂⟩
  intro Ω hfin hne hsub
  obtain ⟨I, rfl⟩ := D.exists_modelIndex_of_finite_subset_apartment hD h₁ hfin hne
    (hsub.trans Set.inter_subset_left)
  obtain ⟨g, hg, he, hfix⟩ := h
  have hall : ∀ y ∈ I.val, g ∈ D.base.zeroSubgroup ⊓ D.base.fixer y :=
    fun y hy => ⟨hfix.1, D.base.mem_fixer.mpr
      (D.base.apartment.mem_pointwiseFixer.mp hfix.2 y (hsub hy))⟩
  refine ⟨I, rfl, g, hg, he, ?_, ?_⟩
  · rw [D.neutral_integralPoints_eq_iInf_zero_inf_fixer hD]
    exact Subgroup.mem_iInf.mpr fun y => Subgroup.mem_iInf.mpr (hall y)
  · intro y hy Q hQ
    rw [(hp y Q).mp hQ]
    exact hall y hy

end Langlands.Geometry.Building
