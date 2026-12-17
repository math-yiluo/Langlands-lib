import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelContinuous
import Langlands.Global.AdelicGLMaximalCompactConjugacy
import Langlands.Global.AdelicTestFunctionCompactAverage
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CompactlySupported CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global.GeneralLinearGroupPoints Langlands.Correspondence Langlands.Unramified CompletionPadic
  Langlands.Global.RestrictionSplitCentre Langlands.Automorphic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "A" => AdelicGL F 2
local notation "eGL" => adelicHomeomorph F 2
local notation "ef" => finiteHomeomorph F 2
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)
open Langlands.Global.AdelicBlockEisensteinGeometry Langlands.Global.InfiniteAdelicGroupPoints
local notation "hGL" => isConnectedReductive_generalLinear F (Fin 2)
local notation "I∞" => InfiniteAdelicGroupPoints F G
local notation "j∞" => ofInfinite F G
local notation "K₀" => standardCompactPoints F 2
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "τ" => LeftCosetSpace.rightTranslate Γ
local notation "Disc" => discreteSpectrum F G hGL

/-- Precomposition by left multiplication on compactly supported tests. -/
def leftArgument (b : H) (u : C_c(H, ℂ)) : C_c(H, ℂ) where
  toFun g := u (b * g)
  continuous_toFun := u.continuous.comp (continuous_const.mul continuous_id)
  hasCompactSupport' := u.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft b)

theorem leftArgument_inv (b : H) (u : C_c(H, ℂ)) : leftArgument b⁻¹ (leftArgument b u) = u := by
  ext x
  change u (b * (b⁻¹ * x)) = u x
  rw [mul_inv_cancel_left]

theorem leftArgument_adelic (b : H) {u : C_c(H, ℂ)} (hu : IsAdelicTestFunction F G u) :
    IsAdelicTestFunction F G (leftArgument b u) := by
  obtain ⟨_,hs⟩ := (hGL).exists_smoothOfRelativeDimension
  change IsAdelicTestFunction F G (fun x => u (b * x))
  simpa only [mul_one] using isAdelicTestFunction_comp_mul_mul hs hu b 1

/-- One translation changes the required archimedean invariance for every test. -/
theorem exists_borelTranslation {K : Subgroup H} (hk : IsMaximalCompactSubgroup F G K) :
    ∃ b : I∞, ∀ u : C_c(H, ℂ), LeftFixedAtInfinity K₀ u →
      LeftFixedAtInfinity K (leftArgument (j∞ b) u) := by
  obtain ⟨b,hb⟩ := infiniteAdelicMaximalCompactConjugacy F G
    (K.comap (j∞).toMonoidHom) ((K₀).comap (j∞).toMonoidHom) hGL
    hk.isMaximalCompact_comap_ofInfinite
    (standardCompactPoints_isMaximalCompact F 2).isMaximalCompact_comap_ofInfinite
  refine ⟨b,fun u hu k hk g => ?_⟩
  have hm : j∞ (b * k * b⁻¹) ∈ K₀ := by
    change b * k * b⁻¹ ∈ (K₀).comap (j∞).toMonoidHom
    rw [← hb]
    exact ⟨k,hk,rfl⟩
  change u (j∞ b * (j∞ k * g)) = u (j∞ b * g)
  simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hu _ hm (j∞ b * g)

private theorem commute_sectionPlace (b : I∞) (v : FinitePlace F) (g : FiniteLocalGL F 2 v) :
    Commute (j∞ b) ((eGL).symm (sectionPlace v g)) := by
  have ha : ofFinite F G ((ef).symm (FiniteAdelicGL.localInclusion F 2 v g)) =
      (eGL).symm (sectionPlace v g) := by
    apply (eGL).injective
    rw [adelicHomeomorph_ofFinite, ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
    rfl
  rw [← ha]
  exact factors_commute F G b _

theorem LeftFixedOutside.leftArgument (b : I∞) {u : C_c(H, ℂ)} (hu : LeftFixedOutside V u) :
    LeftFixedOutside V (leftArgument (j∞ b) u) := by
  intro w k x
  have he : Commute (j∞ b) (kpLinearPlaceMap F 1 w.val k.val) := by
    rw [kpLinearPlaceMap_adelic]
    exact commute_sectionPlace b _ _
  change u (j∞ b * (_ * x)) = u (j∞ b * x)
  rw [← mul_assoc, he.eq, mul_assoc, hu]

private theorem sectionWord_translate (b : I∞) (φ : A → ℂ) (l : Words) (x : A) :
    sectionWord V l φ (x * eGL (j∞ b)) = sectionWord V l (fun y => φ (y * eGL (j∞ b))) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨w,m,k⟩ := a
    rw [sectionWord, sectionWord]
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    have he : Commute (eGL (j∞ b)) (sectionPlace w.val g) := by
      simpa only [ContinuousMulEquiv.apply_symm_apply] using (commute_sectionPlace b w.val g).map (eGL)
    refine congrArg (fun z : ℂ => _ * z) ?_
    rw [mul_assoc, he.eq, ← mul_assoc, ih]

private theorem convolution_leftArgument (b : H) (u : C_c(H, ℂ)) (φ : H → ℂ) (x : H) :
    rightConvolution F G (leftArgument b u) φ x = rightConvolution F G u φ (x * b⁻¹) := by
  unfold rightConvolution
  rw [← integral_mul_left_eq_self (fun a => u a * φ (x * b⁻¹ * a)) b]
  apply integral_congr_ae
  exact Eventually.of_forall fun a => by
    change u (b * a) * φ (x * a) = u (b * a) * φ (x * b⁻¹ * (b * a))
    rw [mul_assoc x, inv_mul_cancel_left]

theorem RealizesSectionWord.leftArgument (b : I∞) {l : Words} {u v : C_c(H, ℂ)}
    (h : RealizesSectionWord V l u v) :
    RealizesSectionWord V l (leftArgument (j∞ b) u) (leftArgument (j∞ b) v) := by
  intro φ hφ x
  have hx (y : A) : (eGL).symm y * (j∞ b)⁻¹ = (eGL).symm (y * eGL (j∞ b⁻¹)) := by
    rw [map_mul, ContinuousMulEquiv.symm_apply_apply, map_inv]
  simp_rw [convolution_leftArgument, hx]
  rw [h φ hφ, sectionWord_translate]

/-- Pull the cutoff back by the same translation as the quotient variable. -/
theorem continuousDiagonal_leftArgument (b : H) (u v : C_c(H, ℂ)) (C : Set Y) :
    continuousDiagonal Disc (canonicalRow hGL (leftArgument b⁻¹ u))
      (canonicalRow hGL (leftArgument b⁻¹ v)) (τ b ⁻¹' C) =
    continuousDiagonal Disc (canonicalRow hGL u) (canonicalRow hGL v) C := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hGL
  have hr (f : C_c(H, ℂ)) (x : Y) : canonicalRow hGL (leftArgument b⁻¹ f) x = canonicalRow hGL f (τ b x) := by
    induction x using Quotient.inductionOn with
    | h a =>
      apply ext_inner_right ℂ
      intro z
      change inner ℂ (canonicalRow hGL _ (LeftCosetSpace.mk Γ a)) z =
        inner ℂ (canonicalRow hGL _ (LeftCosetSpace.mk Γ (a * b))) z
      rw [canonicalRow_mk, canonicalRow_mk, canonicalL2Smoothing, canonicalL2Smoothing,
        convolution_leftArgument, inv_inv]
  unfold continuousDiagonal
  simp_rw [hr]
  exact (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hGL b).setIntegral_preimage_emb
    (LeftCosetSpace.rightTranslateHomeomorph Γ b).toMeasurableEquiv.measurableEmbedding
    (fun x => inner ℂ ((Disc)ᗮ.orthogonalProjectionOnto (canonicalRow hGL u x))
      ((Disc)ᗮ.orthogonalProjectionOnto (canonicalRow hGL v x))) C

end Langlands.KazhdanPatterson.RankTwoMoments
