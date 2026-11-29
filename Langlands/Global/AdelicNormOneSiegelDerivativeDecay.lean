import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Rapid logarithmic Siegel decay of derivatives on the norm-one group -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Set Filter
open scoped CategoryTheory.MonObj NNReal ENNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  InfiniteAdelicGroupPoints RestrictionSplitCentre PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

/-- On every norm-one Siegel set, the function is bounded by the square root of the
minimal-parabolic modulus divided by any prescribed logarithmic height power. -/
def HasNormOneSiegelRapidDecay {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (f : A → ℂ) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i ν T₀ j →
  ∀ (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω → ∀ n : ℕ,
  ∃ B : ℝ, 0 ≤ B ∧ ∀ a x, IsSiegelPoint F G T i ν T₀ j C t Ω a x → x ∈ H →
    ‖f x‖ * adelicLogHeight F G rho x ^ n ≤ B * Real.sqrt (siegelModulus F G T i ν T₀ j a)

/-- A rational-invariant smooth, compact-finite and centre-finite test invariant under the
positive split centre inherits its norm-one rapid logarithmic decay in every right derivative. -/
def NormOneSiegelDerivativeDecayStatement : Prop :=
  IsConnectedReductive G → ∀ (K : Subgroup A) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → ∀ (f : A → ℂ),
    IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
      (K.comap (ofInfinite F G).toMonoidHom) rho f →
    IsLeftInvariantUnder F G (canonicalSubgroup F G) f → HasNormOneSiegelRapidDecay rho f →
    ∀ w : List (smoothModel F d), HasNormOneSiegelRapidDecay rho (adelicIteratedDirectionalValue hsmooth w f)

set_option maxHeartbeats 2800000 in
theorem normOneSiegelDerivativeDecay : NormOneSiegelDerivativeDecayStatement (F := F) (G := G) := by
  intro hG K N d rho hsmooth hcalc hK hrho f hf hcen hdec w T i ν T₀ j hsetup C t Ω hΩ n
  obtain ⟨S, M, hS, hlocal⟩ := adelicLocalL2DerivativeBound F G hG K hsmooth hcalc hK f
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 w
  let e := intrinsicNormOneDecomposition F G hG
  let π (s : A) : A := (e.symm s).2.val
  have hπ : Continuous π := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  let S₁ := π '' S
  have hS₁ : IsCompact S₁ := hS.image hπ
  obtain ⟨L, hL, hHeight⟩ := exists_adelicLogHeight_mul_le rho hrho hS₁.inv
  obtain ⟨B, hB, hDecay⟩ := hdec T i ν T₀ j hsetup C t (Ω * S₁) (hΩ.mul hS₁) n
  let mA : Measure A := Measure.haar
  have hFinite : mA S < ∞ := hS.measure_lt_top
  let c : ℝ := (M : ℝ) * (mA S).toReal
  have hc : 0 ≤ c := mul_nonneg M.coe_nonneg ENNReal.toReal_nonneg
  refine ⟨Real.sqrt c * B * L ^ n, by positivity, fun a x hx hxOne => ?_⟩
  let σ := adelicLogHeight F G rho
  let z := Real.sqrt (siegelModulus F G T i ν T₀ j a)
  let R := (B * L ^ n * z) / σ x ^ n
  have hσ (y : A) : 0 < σ y := zero_lt_one.trans_le (one_le_adelicLogHeight rho y)
  have hR : 0 ≤ R :=
    div_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg (zero_le_one.trans hL) _))
      (Real.sqrt_nonneg _)) (pow_nonneg (hσ x).le _)
  have hbound (s : A) (hs : s ∈ S) : ‖f (x * s)‖ ≤ R := by
    have hs₁ : π s ∈ S₁ := ⟨s, hs, rfl⟩
    have hπOne : π s ∈ H := (e.symm s).2.property
    have hsOne : x * π s ∈ H := (normOneSubgroup F G).mul_mem hxOne hπOne
    have hxS : IsSiegelPoint F G T i ν T₀ j C t (Ω * S₁) a (x * π s) := by
      obtain ⟨z₀, hz₀, u, hu, m, hm, ha, k, hk, ω, hω, hEq⟩ := hx
      refine ⟨z₀, hz₀, u, hu, m, hm, ha, k, hk, ω * π s, mul_mem_mul hω hs₁, ?_⟩
      rw [hEq, mul_assoc]
    have hGrow : σ x ≤ L * σ (x * π s) := by
      have h := hHeight (x * π s) (π s)⁻¹ (Set.inv_mem_inv.mpr hs₁)
      rwa [mul_inv_cancel_right] at h
    have hvs : f (x * s) = f (x * π s) := by
      let a₀ := positivePointMap F G (canonicalTorus F G) (canonicalComponent F G) (e.symm s).1
      have ha₀ : a₀ ∈ canonicalSubgroup F G := by
        rw [canonicalSubgroup_eq_imageSubgroup F G]
        exact ⟨(e.symm s).1.val, (e.symm s).1.property, rfl⟩
      have hsEq : a₀ * π s = s := by
        rw [← intrinsicNormOneDecomposition_apply]
        exact e.apply_symm_apply s
      conv_lhs => rw [← hsEq]
      rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G ha₀) x,
        mul_assoc, hcen a₀ ha₀]
    rw [hvs]
    apply (le_div_iff₀ (pow_pos (hσ x) _)).mpr
    calc ‖f (x * π s)‖ * σ x ^ n ≤ ‖f (x * π s)‖ * (L * σ (x * π s)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσ x).le hGrow n) (norm_nonneg _)
      _ = (‖f (x * π s)‖ * σ (x * π s) ^ n) * L ^ n := by rw [mul_pow]; ring
      _ ≤ (B * z) * L ^ n := mul_le_mul_of_nonneg_right (hDecay a _ hxS hsOne) (by positivity)
      _ = _ := by ring
  have hIntegral : (∫⁻ s in S, ‖f (x * s)‖ₑ ^ 2 ∂mA) ≤ ENNReal.ofReal (R ^ 2) * mA S := by
    have hConst : (∫⁻ _ in S, ENNReal.ofReal (R ^ 2) ∂mA) = ENNReal.ofReal (R ^ 2) * mA S := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [← hConst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with s hs
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound s hs) _)
  have hPow : ‖adelicIteratedDirectionalValue hsmooth w f x‖ ^ 2 ≤ c * R ^ 2 := by
    have h := (hlocal x).trans (mul_le_mul_right hIntegral (M : ℝ≥0∞))
    have hh := ENNReal.toReal_mono (by finiteness : (M : ℝ≥0∞) *
      (ENNReal.ofReal (R ^ 2) * mA S) ≠ ∞) h
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    simpa only [c, mul_assoc, mul_comm (R ^ 2) (mA S).toReal] using hh
  have hFinal : ‖adelicIteratedDirectionalValue hsmooth w f x‖ ≤ Real.sqrt c * R := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
    rw [mul_pow, Real.sq_sqrt hc]
    exact hPow
  calc ‖adelicIteratedDirectionalValue hsmooth w f x‖ * σ x ^ n ≤ (Real.sqrt c * R) * σ x ^ n :=
        mul_le_mul_of_nonneg_right hFinal (pow_nonneg (hσ x).le _)
    _ = Real.sqrt c * B * L ^ n * z := by
        rw [mul_assoc, show R * σ x ^ n = B * L ^ n * z from div_mul_cancel₀ _ (pow_ne_zero _ (hσ x).ne')]
        ring

end Langlands.Global
