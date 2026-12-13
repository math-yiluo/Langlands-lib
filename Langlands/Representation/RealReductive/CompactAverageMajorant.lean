import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.ContinuousMap.Compact

/-! # A test function estimate from a compact average of a reciprocal -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Langlands.RealReductive.CompactCompression

/-- The nonnegative majorant with infinite values at zeros of the denominator. -/
def reciprocal (d : ℝ) : ℝ≥0∞ := (ENNReal.ofReal d)⁻¹

theorem enorm_le_reciprocal {d B : ℝ} (hd : 0 ≤ d) (hB : 0 < B) (z : ℂ)
    (hz : d ≠ 0 → d * ‖z‖ ≤ B) : ‖z‖ₑ ≤ ENNReal.ofReal B * reciprocal d := by
  rcases hd.eq_or_lt with h | h
  · subst d
    simp [reciprocal, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hB).ne']
  rw [reciprocal, ← ENNReal.ofReal_inv_of_pos h, ← ENNReal.ofReal_mul hB.le,
    ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, le_div_iff₀ h, mul_comm]
  exact hz h.ne'

variable {H K : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
  [MeasurableInv H] [MeasurableSpace K] (μ : Measure H) [μ.IsMulLeftInvariant]
  [SFinite μ] (ν : Measure K) [SFinite ν]

private theorem swap_translate (j : K → H) (hj : Measurable j)
    (b : H → ℝ≥0∞) (hb : Measurable b) (d : H → ℝ≥0∞) (hd : Measurable d) :
    (∫⁻ x, ∫⁻ k, b ((j k)⁻¹ * x) * d x ∂ν ∂μ) = ∫⁻ x, ∫⁻ k, b x * d (j k * x) ∂ν ∂μ := by
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop),
    lintegral_lintegral_swap (μ := μ) (ν := ν) (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr
  intro k
  rw [← lintegral_mul_left_eq_self (μ := μ) (fun x => b ((j k)⁻¹ * x) * d x) (j k)]
  simp

/-- A compact average estimate for a reciprocal gives a test estimate for the weighted
average paired with a function whose numerator is bounded. -/
theorem test_average_le (j : K → H) (hj : Measurable j)
    (a : K → ℂ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A)
    (D : H → ℝ) (hD : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (Θ : H → ℂ) (B : ℝ) (hB : 0 < B) (hΘ : ∀ x, D x ≠ 0 → D x * ‖Θ x‖ ≤ B)
    (W : H → ℝ) (hw : ∀ x, 0 ≤ W x)
    (havg : ∀ᵐ x ∂μ, (∫⁻ k, reciprocal (D (j k * x)) ∂ν) ≤ ENNReal.ofReal (W x))
    (f : H → ℂ) (hf : Measurable f) (hint : Integrable (fun x => ‖f x‖ * W x) μ) :
    ‖∫ x, (∫ k, a k * f ((j k)⁻¹ * x) ∂ν) * Θ x ∂μ‖ ≤
      A * B * ∫ x, ‖f x‖ * W x ∂μ := by
  have hnon : ∀ x, 0 ≤ ‖f x‖ * W x := fun x => mul_nonneg (norm_nonneg _) (hw x)
  have hpos : 0 ≤ ∫ x, ‖f x‖ * W x ∂μ := integral_nonneg hnon
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
    ENNReal.ofReal_mul (mul_nonneg hA hB.le), ENNReal.ofReal_mul hA,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnon)]
  let C := ENNReal.ofReal A * ENNReal.ofReal B
  let b := fun x => C * ‖f x‖ₑ
  let d := fun x => reciprocal (D x)
  have hb : Measurable b := by unfold b; fun_prop
  have hdm : Measurable d := by unfold d reciprocal; fun_prop
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ x, ∫⁻ k, b ((j k)⁻¹ * x) * d x ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      refine (mul_le_mul_left (enorm_integral_le_lintegral_enorm _) _).trans ?_
      rw [← lintegral_mul_const' _ _ (enorm_ne_top)]
      apply lintegral_mono
      intro k
      dsimp only
      rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hak : ‖a k‖ₑ ≤ ENNReal.ofReal A := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ha k)
      refine (mul_le_mul' (mul_le_mul_left hak _) (enorm_le_reciprocal (hd x) hB _ (hΘ x))).trans ?_
      unfold b C d
      exact le_of_eq (by ac_rfl)
    _ = _ := swap_translate μ ν j hj b hb d hdm
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      apply lintegral_mono_ae
      filter_upwards [havg] with x hx
      rw [lintegral_const_mul _ (show Measurable fun k => d (j k * x) by fun_prop),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← mul_assoc]
      exact mul_le_mul_right hx _

open scoped InnerProductSpace

/-- Localize an integral bound at a point using nonnegative scalar tests. -/
theorem pointwise_of_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [m.IsOpenPosMeasure] [IsLocallyFiniteMeasure m]
    (T : X → ℂ) (hT : Continuous T) (W : X → ℝ) (hW : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (x : X) (htest : ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ φ : X → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ φ x = 1 ∧
        Function.support φ ⊆ U ∧ ‖∫ y, φ y • T y ∂m‖ ≤ ∫ y, φ y * W y ∂m) :
    ‖T x‖ ≤ W x := by
  by_contra! h
  let r := ‖T x‖
  have hr : 0 < r := (hw x).trans_lt h
  let U := {y | r * W y < ⟪T x, T y⟫_ℝ}
  have ho : IsOpen U := isOpen_lt (continuous_const.mul hW) (continuous_const.inner hT)
  have hx : x ∈ U := by
    change r * W x < ⟪T x, T x⟫_ℝ
    rw [real_inner_self_eq_norm_sq, sq]
    exact mul_lt_mul_of_pos_left h hr
  obtain ⟨φ, hφ, hc, hnn, h1, hs, hi⟩ := htest U ho hx
  let F (y : X) := φ y • T y
  let G (y : X) := φ y * W y
  have hf : Continuous F := hφ.smul hT
  have hg : Continuous G := hφ.mul hW
  have hfi : Integrable F m := hf.integrable_of_hasCompactSupport hc.smul_right
  have hgi : Integrable G m := hg.integrable_of_hasCompactSupport (hc.mul_right)
  have hL : Integrable (fun y => ⟪T x, F y⟫_ℝ) m := (innerSL ℝ (T x)).integrable_comp hfi
  have hp : 0 < ∫ y, ⟪T x, F y⟫_ℝ - r * G y ∂m := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := x)
      ((continuous_const.inner hf).sub (continuous_const.mul hg)) (hL.sub (hgi.const_mul r))
    · intro y
      change 0 ≤ ⟪T x, F y⟫_ℝ - r * G y
      simp only [F, G, real_inner_smul_right, sub_nonneg, mul_left_comm r (φ y)]
      by_cases hy : φ y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hs hy)) (hnn y)
    · change ⟪T x, F x⟫_ℝ - r * G x ≠ 0
      simp only [F, G, h1, one_smul, one_mul]
      exact sub_ne_zero.mpr (ne_of_gt hx)
  rw [integral_sub hL (hgi.const_mul r), integral_const_mul, integral_inner hfi, sub_pos] at hp
  have hb : ⟪T x, ∫ y, F y ∂m⟫_ℝ ≤ ‖T x‖ * ‖∫ y, F y ∂m‖ :=
    real_inner_le_norm _ _
  exact hp.not_ge (hb.trans (mul_le_mul_of_nonneg_left hi hr.le))

end Langlands.RealReductive.CompactCompression
