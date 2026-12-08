import Langlands.Global.RankinSelberg.ComplexCompactDiracBigCell
import Langlands.Global.RankinSelberg.ComplexCompactDiracIwasawa
import Langlands.Global.RankinSelberg.ComplexStandardCompactBanachAction
import Langlands.Global.RankinSelberg.RealStandardCompactDiracProof

/-! # Quantitative compact Dirac limit for complex principal series -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
open scoped Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open ComplexStandardCompactBanach (compactRestriction translate)
open ComplexPrincipalSeriesExtension (extension)
open LowerUnipotentRestriction (IsLowerUnipotent)
open RealCompactDirac (growthExponent growthExponent_nonneg lowerConstant scaleFactor)
open RealStandardCompactDirac (norm_scaleFactor_pos norm_scaleFactor_inv_le)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "G" => Langlands.GeneralLinear n ℂ

/-- Diagonal scaling by the powers `t^(n - 1 - i)` when `t ≥ 1`. -/
def scaleElement (n : ℕ) (t : ℝ) : Langlands.GeneralLinear n ℂ :=
  Iwasawa.diagonalUnits (scaleUnits n t)

theorem unitHeight_scaleElement_le {t : ℝ} (ht : 1 ≤ t) :
    Langlands.Archimedean.unitHeight (A := Mat) (scaleElement n t) ≤ t ^ (n - 1) := by
  have hτ (i : Fin n) : ((RealCompactDirac.scaleUnits n t i : ℝˣ) : ℝ) =
      t ^ (n - 1 - (i : ℕ)) := by rw [RealCompactDirac.scaleUnits_val, max_eq_left ht]
  have h1 : (1 : ℝ) ≤ t ^ (n - 1) := one_le_pow₀ ht
  refine max_le h1 (max_le ?_ ?_)
  · rw [scaleElement, Iwasawa.diagonalUnits_val, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    change ‖(((RealCompactDirac.scaleUnits n t i : ℝˣ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, hτ, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ ht (Nat.sub_le _ _)
  · rw [scaleElement, ← map_inv, Iwasawa.diagonalUnits_val, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.inv_apply, scaleUnits, ← map_inv]
    change ‖((((RealCompactDirac.scaleUnits n t i)⁻¹ : ℝˣ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, Units.val_inv_eq_inv_val, hτ,
      abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ ht)).trans h1

private theorem exists_pointwise_error (ds : List ComplexCharacterData) :
    ∃ (p : ℕ) (K : ℝ), 0 ≤ K ∧
      ∀ {m : ℕ}, 1 ≤ m → growthExponent (fun i : Fin n => 2 * dualExponent n ds i) +
        ((p + 1 : ℕ) : ℝ) ≤ 2 * m →
      ∀ (ψ : C(U, ℂ)) (L : ℝ), 0 ≤ L → IsInversePhaseCovariant ds ψ →
        (∀ a b : U, ‖ψ a - ψ b‖ ≤ L * ‖a.val - b.val‖) →
      ∀ (k : U) {t : ℝ}, 1 ≤ t →
        ‖seedProfile ds m k * extension (dualExponent n ds) ψ
              (Unitary.toUnits k * (scaleElement n t)⁻¹) -
            scaleFactor (fun i => 2 * dualExponent n ds i) t *
              weight ds m (fun i => 2 * dualExponent n ds i) k * ψ 1‖ ≤
          ‖scaleFactor (fun i => 2 * dualExponent n ds i) t‖ * (t⁻¹ * K * (‖ψ‖ + L)) := by
  obtain ⟨p, C, hC, hbound⟩ := exists_norm_extension_sub_one_le (dualExponent n ds)
  let D := (n : ℝ) * lowerConstant n
  have hD : 0 ≤ D := by dsimp [D, lowerConstant]; positivity
  let K := C * D * (1 + D) ^ p
  have hK : 0 ≤ K := by positivity
  refine ⟨p, K, hK, fun {m} hm hmp ψ L hL hψ hLip k {t} ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let Q := cornerProduct k.val
  let s := dualExponent n ds
  let r : Fin n → ℂ := fun i => 2 * s i
  let c := scaleFactor r t
  change ‖seedProfile ds m k * extension s ψ (Unitary.toUnits k * (scaleElement n t)⁻¹) -
    c * weight ds m r k * ψ 1‖ ≤ ‖c‖ * (t⁻¹ * K * (‖ψ‖ + L))
  by_cases hQ : Q = 0
  · change cornerProduct k.val = 0 at hQ
    have hseed : seedProfile ds m k = 0 := by
      rw [seedProfile, hQ, zero_pow (show 2 * m ≠ 0 by omega), Complex.ofReal_zero, mul_zero]
    rw [hseed, weight_of_cornerProduct_eq_zero ds hm r k hQ, zero_mul,
      mul_zero, zero_mul, sub_zero, norm_zero]
    positivity
  have hQpos : 0 < Q := lt_of_le_of_ne (cornerProduct_nonneg k.val) (fun h => hQ h.symm)
  obtain ⟨Y, hY, hy, hdecomp⟩ := bigCell_decomposition ds m hψ k hQpos ht
  let y := ‖(Y : Mat) - 1‖
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ t⁻¹ * (D / Q) := by simpa only [D, mul_div_assoc] using hy
  have hQy : Q * y ≤ t⁻¹ * D := calc
    _ ≤ Q * (t⁻¹ * (D / Q)) := mul_le_mul_of_nonneg_left hy' hQpos.le
    _ = _ := by field_simp
  have hQz : Q * (1 + y) ≤ 1 + D := calc
    _ = Q + Q * y := by ring
    _ ≤ 1 + t⁻¹ * D := add_le_add (cornerProduct_le_one k) hQy
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hD (inv_le_one_of_one_le₀ ht))
  have hpow : Q ^ (p + 1) * (C * (‖ψ‖ + L) * y * (1 + y) ^ p) ≤
      t⁻¹ * K * (‖ψ‖ + L) := by
    calc
      _ = C * (‖ψ‖ + L) * (Q * y) * (Q * (1 + y)) ^ p := by
        rw [pow_succ Q, mul_pow]
        ring
      _ ≤ C * (‖ψ‖ + L) * (t⁻¹ * D) * (1 + D) ^ p := by gcongr
      _ = _ := by dsimp [K]; ring
  rw [scaleElement, hdecomp, ← mul_sub, norm_mul, norm_mul c, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  calc
    _ ≤ Q ^ (p + 1) * (C * (‖ψ‖ + L) * y * (1 + y) ^ p) :=
      mul_le_mul (norm_weight_le_pow ds hm hmp k) (hbound ψ L hL hLip Y hY)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := hpow

/-- Compact profile of a scalar multiple of a right translate of a standard vector. -/
def translatedProfile (ds : List ComplexCharacterData) (b : ℂ) (g : G)
    (ξ : complexStandardModule n ds) : C(U, ℂ) :=
  b • compactRestriction ds (translate ds g ξ)

theorem translatedProfile_apply (ds : List ComplexCharacterData) (b : ℂ) (g : G)
    (ξ : complexStandardModule n ds) (k : U) :
    translatedProfile ds b g ξ k = b * ξ.val (Unitary.toUnits k * g) := rfl

/-- A compact Dirac family with polynomially controlled scalars and diagonal translates.
The error in inverse-phase-covariant polynomial tests decays as `t⁻¹`. -/
def ComplexStandardCompactDiracStatement : Prop :=
  ∀ (n : ℕ) (ds : List ComplexCharacterData),
    ∃ ξ : complexStandardModule n ds,
      ξ.val ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ))
        (unitaryCompact ℂ n) ∧
      ∃ (C : ℝ) (N : ℕ) (b : ℝ → ℂ), 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
        Langlands.Archimedean.unitHeight (A := Matrix (Fin n) (Fin n) ℂ) (scaleElement n t) ≤ C * t ^ N ∧
        ‖b t‖ ≤ C * t ^ N ∧
        ∀ (ψ : C(Matrix.unitaryGroup (Fin n) ℂ, ℂ)) (L : ℝ), 0 ≤ L →
          (ψ : Matrix.unitaryGroup (Fin n) ℂ → ℂ) ∈ UnitaryFinitePolynomial.polynomialFunctions n →
          IsInversePhaseCovariant ds ψ →
          (∀ a k : Matrix.unitaryGroup (Fin n) ℂ, ‖ψ a - ψ k‖ ≤ L * ‖a.val - k.val‖) →
          ‖(∫ k, translatedProfile ds (b t) (scaleElement n t) ξ k * ψ k ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n) -
              ψ 1‖ ≤ C * t⁻¹ * (‖ψ‖ + L)

theorem complexStandardCompactDirac : ComplexStandardCompactDiracStatement := by
  intro n ds
  let s := dualExponent n ds
  let r : Fin n → ℂ := fun i => 2 * s i
  obtain ⟨p, K, hK0, hK⟩ := exists_pointwise_error (n := n) ds
  obtain ⟨M, hM⟩ := exists_re_integral_weight_pos (n := n) ds r
  obtain ⟨j, hj⟩ := exists_nat_ge (growthExponent r + (↑(p + 1 : ℕ) : ℝ))
  let m := max M (j + 1)
  have hm : 1 ≤ m := (Nat.le_add_left 1 j).trans (le_max_right _ _)
  have hmp : growthExponent r + (↑(p + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := calc
    _ ≤ (j : ℝ) := hj
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.le_succ j).trans (le_max_right M (j + 1))
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmcont : growthExponent r + 1 ≤ 2 * (m : ℝ) := by
    push_cast at hmp
    linarith [Nat.cast_nonneg (α := ℝ) p]
  let I := ∫ k, weight ds m r k ∂Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
  have hIre : 0 < I.re := hM m (le_max_left _ _)
  have hI : I ≠ 0 := fun h => by rw [h, Complex.zero_re] at hIre; exact (lt_irrefl _ hIre)
  have hIn : 0 < ‖I‖ := norm_pos_iff.mpr hI
  let C := max 1 (max ‖I‖⁻¹ (‖I‖⁻¹ * K))
  let Q := ⌈((n - 1 : ℕ) : ℝ) * growthExponent r⌉₊
  let N := max (n - 1) Q
  let b := fun t => (scaleFactor r t * I)⁻¹
  have hmem := Submodule.mem_inf.mp (seedVector_mem (n := n) ds m)
  let ξ : complexStandardModule n ds := ⟨seedVector ds m, hmem.1⟩
  refine ⟨ξ, hmem.2, C, N, b, zero_lt_one.trans_le (le_max_left _ _), fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  refine ⟨?_, ?_, fun ψ L hL hpoly hψ hLip => ?_⟩
  · calc
      _ ≤ t ^ (n - 1) := unitHeight_scaleElement_le ht
      _ ≤ t ^ N := pow_le_pow_right₀ ht (le_max_left _ _)
      _ ≤ C * t ^ N := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · change ‖(scaleFactor r t * I)⁻¹‖ ≤ _
    rw [norm_inv, norm_mul, mul_inv]
    calc
      _ ≤ t ^ Q * ‖I‖⁻¹ := mul_le_mul_of_nonneg_right (norm_scaleFactor_inv_le r ht) (by positivity)
      _ ≤ t ^ N * ‖I‖⁻¹ := by gcongr; exact le_max_right _ _
      _ ≤ _ := by rw [mul_comm (t ^ N)]; gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · let c := scaleFactor r t
    let μ := Langlands.Global.RankinSelbergGlobal.ComplexGodement.compactMatrixHaar n
    let A := scaleElement n t
    let F : Matrix.unitaryGroup (Fin n) ℂ → ℂ :=
      fun k => seedProfile ds m k * extension s ψ (Unitary.toUnits k * A⁻¹)
    let W : Matrix.unitaryGroup (Fin n) ℂ → ℂ := weight ds m r
    have hc : c ≠ 0 := norm_pos_iff.mp (norm_scaleFactor_pos r t)
    have hpair : (∫ k, translatedProfile ds (b t) A ξ k * ψ k ∂μ) =
        (c * I)⁻¹ * ∫ k, F k ∂μ := by
      simp_rw [translatedProfile_apply, mul_assoc]
      rw [integral_const_mul, integral_translate_eq ξ.property hpoly hψ A]
      simp only [ξ, seedVector_unitary, F, b, c, s]
      rfl
    have hFcont : Continuous F :=
      (continuous_seedProfile ds m).mul
        ((dualExtension_mem_principalSeries hpoly hψ).1.continuous.comp
          (continuous_unitary_toUnits.mul continuous_const))
    have hF : Integrable F μ := hFcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hW : Integrable W μ :=
      (continuous_weight ds hm hmcont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hG : Integrable (fun k => c * W k * ψ 1) μ := (hW.const_mul c).mul_const (ψ 1)
    have hGint : (∫ k, c * W k * ψ 1 ∂μ) = c * I * ψ 1 := by
      rw [integral_mul_const, integral_const_mul]
    have hdiff : (c * I)⁻¹ * (∫ k, F k ∂μ) - ψ 1 =
        (c * I)⁻¹ * ∫ k, (F k - c * W k * ψ 1) ∂μ := by
      rw [integral_sub hF hG, hGint, mul_sub]
      congr 1
      field_simp
    rw [hpair, hdiff, norm_mul, norm_inv, norm_mul]
    have hbound : ‖∫ k, (F k - c * W k * ψ 1) ∂μ‖ ≤
        ‖c‖ * (t⁻¹ * K * (‖ψ‖ + L)) := by
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall fun k => hK hm hmp ψ L hL hψ hLip k ht)
    calc
      _ ≤ (‖c‖ * ‖I‖)⁻¹ * (‖c‖ * (t⁻¹ * K * (‖ψ‖ + L))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (‖I‖⁻¹ * K) * t⁻¹ * (‖ψ‖ + L) := by field_simp
      _ ≤ _ := by
        gcongr
        exact (le_max_right _ _).trans (le_max_right _ _)

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
