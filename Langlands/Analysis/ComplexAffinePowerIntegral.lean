import Langlands.Analysis.AffineOrthantPowerIntegral
import Mathlib.Analysis.Complex.Basic
import Batteries.Tactic.OpenPrivate

/-! # Inverse powers along complex affine lines -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

open private lintegral_Ioi_affine_rpow from Langlands.Analysis.AffineOrthantPowerIntegral
open private ae_pos_orthant from Langlands.Analysis.AffineOrthantPowerIntegral

private theorem lintegral_real_affine {c : ℝ} (hc : c ≠ 0) (b : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t : ℝ, f (b + c * t)) = (∫⁻ y : ℝ, f y) / ENNReal.ofReal |c| := by
  let F (t : ℝ) := b + c * t
  have hF : Function.Surjective F := by
    intro y
    refine ⟨(y - b) / c, ?_⟩
    dsimp [F]
    field_simp
    ring
  have hF' : Function.Injective F := fun _ _ he => mul_left_cancel₀ hc (add_left_cancel he)
  have hderiv (t : ℝ) : HasDerivAt F c t := by
    simpa [F] using ((hasDerivAt_id t).const_mul c).const_add b
  have hfF : Measurable (fun t : ℝ => f (F t)) := hf.comp (by unfold F; fun_prop)
  have hchange : (∫⁻ y : ℝ, f y) = ENNReal.ofReal |c| * ∫⁻ t : ℝ, f (F t) := by
    calc
      _ = ∫⁻ y in F '' (univ : Set ℝ), f y := by
        rw [Set.image_univ_of_surjective hF, Measure.restrict_univ]
      _ = _ := by
        rw [lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
          (fun t _ => (hderiv t).hasDerivWithinAt) hF'.injOn, Measure.restrict_univ,
          lintegral_const_mul _ hfF]
  apply (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top).mpr
  exact hchange.symm

private theorem lintegral_abs_shifted_rpow {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((a + |y|) ^ (-s))) =
      ENNReal.ofReal (2 * a ^ (1 - s) / (s - 1)) := by
  let f (y : ℝ) := ENNReal.ofReal ((a + |y|) ^ (-s))
  have hpos : (∫⁻ y in Ioi (0 : ℝ), f y) = ENNReal.ofReal (a ^ (1 - s) / (s - 1)) := by
    calc
      _ = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((a + 1 * y) ^ (-s)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro y hy
        simp only [f, abs_of_pos (show 0 < y from hy), one_mul]
      _ = _ := by rw [lintegral_Ioi_affine_rpow ha zero_lt_one hs, one_mul]
  have hneg : (∫⁻ y in Iio (0 : ℝ), f y) = ∫⁻ y in Ioi (0 : ℝ), f y := by
    have himage : (fun y : ℝ => -y) '' Ioi 0 = Iio 0 := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (show -t < 0 from neg_neg_of_pos (show 0 < t from ht))
      · intro hy
        exact ⟨-y, (show 0 < -y from neg_pos.mpr (show y < 0 from hy)), neg_neg y⟩
    have hderiv (y : ℝ) : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
    rw [← himage]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun y _ => (hderiv y).hasDerivWithinAt) neg_injective.injOn]
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, f]
  change (∫⁻ y, f y) = _
  rw [← (volume : Measure ℝ).restrict_add_restrict_compl (s := Ioi 0) measurableSet_Ioi,
    lintegral_add_measure, compl_Ioi,
    ← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := (volume : Measure ℝ)) (a := 0)),
    hneg, hpos, ← ENNReal.ofReal_add]
  · congr 1
    ring
  all_goals exact div_nonneg (Real.rpow_nonneg ha.le _) (sub_pos.mpr hs).le

/-- Inverse powers of the norm on a vertical affine line in the open right
half-plane have an integral bound uniform in the imaginary translate. -/
def ComplexAffinePowerIntegralBoundStatement : Prop :=
  ∀ (a b c s : ℝ), 0 < a → c ≠ 0 → 1 < s →
    (∫⁻ t : ℝ, ENNReal.ofReal (‖(a : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ≤
      ENNReal.ofReal (2 ^ s * (2 * a ^ (1 - s) / (s - 1)) / |c|)

theorem complexAffinePowerIntegralBound : ComplexAffinePowerIntegralBoundStatement := by
  intro a b c s ha hc hs
  let f (y : ℝ) := ENNReal.ofReal ((a + |y|) ^ (-s))
  have hf : Measurable f := by unfold f; fun_prop
  have hbound (t : ℝ) :
      ENNReal.ofReal (‖(a : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s)) ≤
      ENNReal.ofReal (2 ^ s) * f (b + c * t) := by
    let z := (a : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I
    have hre : a ≤ ‖z‖ := by
      simpa [z, abs_of_pos ha, Complex.mul_re] using Complex.abs_re_le_norm z
    have him : |b + c * t| ≤ ‖z‖ := by
      simpa [z, Complex.mul_im] using Complex.abs_im_le_norm z
    have h₀ : 0 < (a + |b + c * t|) / 2 := div_pos (add_pos_of_pos_of_nonneg ha (abs_nonneg _))
      (by norm_num)
    have h₁ : (a + |b + c * t|) / 2 ≤ ‖z‖ := by linarith
    calc
      _ ≤ ENNReal.ofReal (((a + |b + c * t|) / 2) ^ (-s)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h₀ h₁ (by linarith))
      _ = _ := by
        rw [Real.div_rpow (add_nonneg ha.le (abs_nonneg _)) (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        change ENNReal.ofReal ((a + |b + c * t|) ^ (-s) / (2 ^ s)⁻¹) = _
        rw [div_inv_eq_mul, mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine (lintegral_mono hbound).trans_eq ?_
  have hfb : Measurable (fun t : ℝ => f (b + c * t)) := hf.comp (by fun_prop)
  rw [lintegral_const_mul _ hfb, lintegral_real_affine hc b hf,
    show (∫⁻ y : ℝ, f y) = _ from lintegral_abs_shifted_rpow ha hs,
    ← mul_div_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← ENNReal.ofReal_div_of_pos (abs_pos.mpr hc)]

/-- On the positive ray, adding a nonnegative real slope preserves the same
upper bound as for the whole vertical line. -/
theorem complexAffinePowerIntegralBound_Ioi {a b c d s : ℝ}
    (ha : 0 < a) (hc : c ≠ 0) (hd : 0 ≤ d) (hs : 1 < s) :
    (∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (‖((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ≤
      ENNReal.ofReal (2 ^ s * (2 * a ^ (1 - s) / (s - 1)) / |c|) := by
  let F (t : ℝ) := ((a + d * t : ℝ) : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I
  let f (t : ℝ) := (a : ℂ) + ((b + c * t : ℝ) : ℂ) * Complex.I
  have hmajorant : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖F t‖ ^ (-s))) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖f t‖ ^ (-s)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hRe : a ≤ a + d * t := le_add_of_nonneg_right (mul_nonneg hd ht'.le)
    have hnorm : ‖f t‖ ≤ ‖F t‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      apply Real.sqrt_le_sqrt
      simp only [f, F, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      nlinarith [mul_nonneg (sub_nonneg.mpr hRe) (add_nonneg ha.le (ha.le.trans hRe))]
    have hfpos : 0 < ‖f t‖ := ha.trans_le (by
      simpa [f, abs_of_pos ha, Complex.mul_re] using Complex.abs_re_le_norm (f t))
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hfpos hnorm (by linarith))
  exact hmajorant.trans ((setLIntegral_le_lintegral _ _).trans
    (complexAffinePowerIntegralBound a b c s ha hc hs))

/-- Integrating a vertical line over orthant coordinates reduces the real
affine power by one. The bound is uniform in the imaginary translate `B`. -/
theorem complexAffinePowerIntegralBound_orthant
    (n : ℕ) (b : Fin n → ℝ) (a c s : ℝ) (B : (Fin n → ℝ) → ℝ)
    (ha : 0 < a) (hb : ∀ i, 0 < b i) (hc : c ≠ 0) (hs : (n : ℝ) + 1 < s) :
    (∫⁻ x : Fin n → ℝ, (∫⁻ t : ℝ,
      ENNReal.ofReal (‖((a + ∑ i, b i * x i : ℝ) : ℂ) +
        ((B x + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ∂positiveOrthantMeasure n) ≤
      ENNReal.ofReal ((2 ^ s * (2 / (s - 1)) / |c|) *
        (a ^ ((n : ℝ) - (s - 1)) / ((∏ i, b i) * ∏ i : Fin n, (s - 1 - ((i.val : ℝ) + 1))))) := by
  let A (x : Fin n → ℝ) := a + ∑ i, b i * x i
  let C := 2 ^ s * (2 / (s - 1)) / |c|
  have hs₁ : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound :
      (∫⁻ x : Fin n → ℝ, (∫⁻ t : ℝ,
        ENNReal.ofReal (‖(A x : ℂ) + ((B x + c * t : ℝ) : ℂ) * Complex.I‖ ^ (-s)))
        ∂positiveOrthantMeasure n) ≤
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal C * ENNReal.ofReal (A x ^ (-(s - 1)))
          ∂positiveOrthantMeasure n := by
    apply lintegral_mono_ae
    filter_upwards [ae_pos_orthant n] with x hx
    have hAx : 0 < A x := add_pos_of_pos_of_nonneg ha
      (Finset.sum_nonneg fun i _ => mul_nonneg (hb i).le (hx i).le)
    refine (complexAffinePowerIntegralBound (A x) (B x) c s hAx hc hs₁).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC]
    congr 1
    rw [show -(s - 1) = 1 - s by ring]
    dsimp [C]
    ring
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ (by unfold A; fun_prop)]
  exact congrArg (ENNReal.ofReal C * ·) (affineOrthantPowerIntegral n b a (s - 1) ha hb
    (by linarith)) |>.trans (ENNReal.ofReal_mul hC).symm

end Langlands.Analysis
