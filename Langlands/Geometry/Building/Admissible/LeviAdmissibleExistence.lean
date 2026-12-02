import Langlands.Geometry.Building.Admissible.LeviApartmentComparison
import Langlands.Geometry.Building.Admissible.CompositionProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.SplitCentralEmbedding
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SimplyConnected.SplitTorusCentralizerDerivedGeometricReduction

/-! # Admissible maps for Levi inclusions with arbitrary base tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] {M H : GroupScheme (Spec (CommRingCat.of F))}

/-- The factor of the defining split torus through its Levi centralizer is central. -/
theorem isCentral_torusCentralizerLift
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ H} {m : M ⟶ H}
    (hm : (torusCentralizer a).IsRepresentedBy m) {b : A.toGrp ⟶ M} (hb : b ≫ m = a) :
    IsCentral b := by
  apply isCentral_of_range_le_torusCentralizer hm.1
  rw [hb]
  exact hm.2.le

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom M.X.hom]

/-- A maximal split torus of the centralizer of a split subtorus is ambient maximal. -/
theorem isMaximalSplitTorus_levi (B : ValuationBuildingData M)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ H} {m : M ⟶ H}
    (ha : IsSplitSubtorus a) (hm : (torusCentralizer a).IsRepresentedBy m)
    (hmc : IsClosedSubgroup m) : IsMaximalSplitTorus (B.i ≫ m) := by
  let b := torusCentralizerFactor a hm
  have hbc : IsCentralSplitTorus b :=
    ⟨⟨ha.1, isClosedSubgroup_torusCentralizerFactor a hm hmc ha.2⟩,
      isCentral_torusCentralizerFactor a hm⟩
  obtain ⟨j, hj, _, _⟩ := hbc.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  apply B.isMaximalSplitTorus.comp_of_torusCentralizer_le_range hmc
  rw [hm.2]
  have hf : CommGroupScheme.groupHom j ≫ B.i ≫ m = a := by
    rw [← Category.assoc, hj]
    exact torusCentralizerFactor_comp a hm
  exact torusCentralizer_le_of_factor (B.i ≫ m) a _ hf

variable [IsAffineHom H.X.hom]

section Rebase

variable (B : ValuationBuildingData H) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : S.toGrp ⟶ H} (σ : B.S ≅ S) (k : rationalPoints H)
    (h : B.i ≫ (H.innerIso k).hom = CommGroupScheme.groupHom σ.hom ≫ j)

local notation "C" => B.basedTransport σ (H.innerIso k) h

/-- Change from the conjugated datum back to the original reduced building. -/
private def rebaseReduced (z : (C).ReducedBuilding) : B.ReducedBuilding :=
  k • (B.basedBuildingEquiv σ (H.innerIso k) h).symm z

include h in
private theorem isAdmissibleMap_rebaseReduced :
    IsAdmissibleMap (C) B (𝟙 H) (rebaseReduced B σ k h) := by
  let E := B.basedBuildingEquiv σ (H.innerIso k) h
  let Q := B.basedApartmentEquiv σ (H.innerIso k) h
  have hconj (g : rationalPoints H) :
      rationalPoints.map (H.innerIso k).hom (k⁻¹ * g * k) = g := by
    rw [rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hact (g : rationalPoints H) (z : (C).ReducedBuilding) :
      E.symm (g • z) = (k⁻¹ * g * k) • E.symm z := by
    apply E.injective
    rw [E.apply_symm_apply, show ∀ p y, E (p • y) =
      rationalPoints.map (H.innerIso k).hom p • E y from B.basedBuildingEquiv_smul σ _ h,
      hconj, E.apply_symm_apply]
  constructor
  · intro g z
    change k • E.symm (g • z) = rationalPoints.map (𝟙 H) g • (k • E.symm z)
    have hid : rationalPoints.map (𝟙 H) g = g := by
      rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [hact, hid, ← mul_smul, ← mul_smul]
    congr 1
    group
  · intro g
    refine ⟨g * k, σ.inv, ?_, Q.symm, ?_, ?_⟩
    · change j ≫ (H.innerIso g).hom ≫ 𝟙 H =
        CommGroupScheme.groupHom σ.inv ≫ B.i ≫ (H.innerIso (g * k)).hom
      rw [Category.comp_id, innerIso_mul_hom, ← Category.assoc B.i, h]
      change j ≫ (H.innerIso g).hom = (DatumTransport.torusGrpIso σ).inv ≫
        (DatumTransport.torusGrpIso σ).hom ≫ j ≫ (H.innerIso g).hom
      simp only [Iso.inv_hom_id_assoc]
    · intro x
      change k • E.symm (g • (C).apartmentMap x) = (g * k) • B.apartmentMap (Q.symm x)
      have ha : E.symm ((C).apartmentMap x) = B.apartmentMap (Q.symm x) := by
        apply E.injective
        rw [E.apply_symm_apply, show ∀ y, E (B.apartmentMap y) =
          (C).apartmentMap (Q y) from B.basedBuildingEquiv_apartmentMap σ _ h,
          Q.apply_symm_apply]
      rw [hact, ha, ← mul_smul]
      congr 1
      group
    · intro v x
      apply Q.injective
      rw [Q.apply_symm_apply, Q.map_vadd, Q.apply_symm_apply]
      change (Submodule.Quotient.mk v : TranslationSpace (C).i) +ᵥ x =
        (Submodule.Quotient.mk (cocharacterRealCongr σ (cocharacterMapReal σ.inv v)) :
          TranslationSpace (C).i) +ᵥ x
      have he (w : V S) : cocharacterRealCongr σ (cocharacterMapReal σ.inv w) = w := by
        change cocharacterRealCongr σ ((cocharacterRealCongr σ).symm w) = w
        exact (cocharacterRealCongr σ).apply_symm_apply w
      rw [he v]

end Rebase

/-- Existence in the Levi case for the supplied building data of both groups. -/
theorem exists_isAdmissibleEnlargedMap_torusCentralizer
    (B : ValuationBuildingData M) (D : ValuationBuildingData H)
    {T : B.ApartmentSplitting} (hT : B.SatisfiesAffineApartmentAxiom T)
    {U : D.ApartmentSplitting} (hU : D.SatisfiesAffineApartmentAxiom U)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ H} {m : M ⟶ H}
    (ha : IsSplitSubtorus a) (hm : (torusCentralizer a).IsRepresentedBy m)
    (hmc : IsClosedSubgroup m) :
    ∃ ψ : B.EnlargedBuilding → D.EnlargedBuilding, IsAdmissibleEnlargedMap B D m ψ := by
  let : Smooth H.X.hom := D.isConnectedReductive.smooth
  let : ConnectedSpace H.X.left := D.isConnectedReductive.connectedSpace
  let : Smooth M.X.hom := B.isConnectedReductive.smooth
  have hi := isMaximalSplitTorus_levi B ha hm hmc
  let : Mono (B.i ≫ m).hom.hom.left := mono_of_isMaximalSplitTorus hi
  obtain ⟨k, s, hs⟩ := (maximalSplitTorusConjugacy F H D.isConnectedReductive).1
    D.S B.S D.i (B.i ≫ m) D.isMaximalSplitTorus hi
  let σ := CommGroupScheme.isoOfGroupIso s
  let C := D.basedTransport σ (H.innerIso k) hs
  have hC := hU.basedTransport D σ (H.innerIso k) hs
  obtain ⟨ζ, hζ⟩ := ha.1.exists_cocharacter_centralizer_eq a
  let b := torusCentralizerFactor a hm
  have hbc : IsCentralSplitTorus b :=
    ⟨⟨ha.1, isClosedSubgroup_torusCentralizerFactor a hm hmc ha.2⟩,
      isCentral_torusCentralizerFactor a hm⟩
  obtain ⟨j, hj, _, _⟩ := hbc.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  have hχ : CommGroupScheme.groupHom (ζ ≫ j) ≫ (B.i ≫ m) = CommGroupScheme.groupHom ζ ≫ a := by
    change (CommGroupScheme.groupHom ζ ≫ CommGroupScheme.groupHom j) ≫ B.i ≫ m = _
    rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom j), hj,
      torusCentralizerFactor_comp]
  have he : (Dynamic.centralizer (CommGroupScheme.groupHom (ζ ≫ j) ≫ (B.i ≫ m))).IsRepresentedBy m := by
    rwa [hχ, hζ]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B.EnlargedBuilding → C.EnlargedBuilding,
      IsAdmissibleEnlargedMap B C m ψ :=
    exists_isAdmissibleEnlargedMap_sameTorus B m C.isMaximalSplitTorus C.isConnectedReductive
      C.apartment C.centralizer C.isOmegaCompatible (ζ ≫ j) he hmc
      (enlargedTranslation_bijective _ hT) (enlargedTranslation_bijective _ hC)
  have hred := isAdmissibleMap_rebaseReduced D σ k hs
  let ρ : C.EnlargedBuilding → D.EnlargedBuilding :=
    fun z => (rebaseReduced D σ k hs z.1, centralFactorMap (𝟙 H) z.2)
  refine ⟨ρ ∘ ψ, ?_⟩
  simpa only [Category.comp_id] using
    (admissibleComposition F M H H B C D m (𝟙 H)).1 ψ ρ hψ hred.enlarged

end Langlands.Geometry.Building.ValuationBuildingData
