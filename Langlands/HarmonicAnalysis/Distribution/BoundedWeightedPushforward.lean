import Langlands.HarmonicAnalysis.Distribution.IntegrablePushforward
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Weighted bounds for integrable pushforward densities -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Filter Function MeasureTheory Set
open scoped ENNReal ComplexConjugate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A positive almost-everywhere weight in a dominated pushforward implies
absolute continuity of the unweighted pushforward. -/
theorem map_absolutelyContinuous_of_lintegral_le {μ : Measure X} {ν : Measure Y}
    {p : X → Y} (hp : Measurable p) {d : X → ℝ≥0∞}
    (hd : Measurable d) (hd₀ : ∀ᵐ x ∂μ, d x ≠ 0) {C : ℝ≥0∞}
    (h : ∀ f : Y → ℝ≥0∞, Measurable f → (∫⁻ x, d x * f (p x) ∂μ) ≤ C * ∫⁻ y, f y ∂ν) :
    μ.map p ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hnull
  let f : Y → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hL := h f hf
  have hR : ∫⁻ y, f y ∂ν = 0 := (lintegral_indicator_one hs).trans hnull
  rw [hR, mul_zero] at hL
  have hZ := (lintegral_eq_zero_iff (hd.mul (hf.comp hp))).mp (nonpos_iff_eq_zero.mp hL)
  rw [Measure.map_apply hp hs]
  have hAe : ∀ᵐ x ∂μ, p x ∉ s := by
    filter_upwards [hZ, hd₀] with x hx hx₀
    intro hxS
    change d x * s.indicator 1 (p x) = 0 at hx
    exact hx₀ (by simpa only [indicator_of_mem hxS, Pi.one_apply, mul_one] using hx)
  change μ {x | p x ∈ s} = 0
  simpa only [ae_iff, not_not] using hAe

private theorem norm_inversePhase_le (z : ℂ) : ‖conj z / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · simp [div_self hz]

private theorem mul_inversePhase (z : ℂ) : z * (conj z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [mul_div_assoc', Complex.mul_conj', pow_two, mul_div_cancel_right₀]
    exact_mod_cast norm_ne_zero_iff.mpr hz

/-- An integrable pushforward has an essentially bounded weighted density if the
weighted norm of its source integrals is dominated on every measurable preimage. -/
def BoundedWeightedPushforwardStatement (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (p : X → Y) (f : X → ℂ) (w : Y → ℝ) (C : ℝ) : Prop :=
  Measurable p → μ.map p ≪ ν → Integrable f μ → Measurable w → (∀ y, 0 ≤ w y) →
  (∃ b : ℝ, ∀ y, w y ≤ b) →
  (∀ s : Set Y, MeasurableSet s →
    (∫ x, ‖f x‖ * s.indicator w (p x) ∂μ) ≤ C * ν.real s) →
  ∃ r : Y → ℂ, Integrable r ν ∧ (∀ g : Y → ℂ, Measurable g →
    (∃ b : ℝ, ∀ y, ‖g y‖ ≤ b) → (∫ y, r y * g y ∂ν) = ∫ x, f x * g (p x) ∂μ) ∧
    ∀ᵐ y ∂ν, ‖r y‖ * w y ≤ C

theorem boundedWeightedPushforward (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (p : X → Y) (f : X → ℂ) (w : Y → ℝ) (C : ℝ) :
    BoundedWeightedPushforwardStatement μ ν p f w C := by
  intro hp hAC hf hw hw₀ hwb hDom
  obtain ⟨b, hb⟩ := hwb
  obtain ⟨r₀, hr₀, hR₀⟩ := integrablePushforward hp hAC f hf
  let hr := hr₀.aestronglyMeasurable
  let r := hr.mk r₀
  have hrm : Measurable r := hr.measurable_mk
  have hr' : Integrable r ν := hr₀.congr hr.ae_eq_mk
  have hR (g : Y → ℂ) (hg : Measurable g) (hgb : ∃ a : ℝ, ∀ y, ‖g y‖ ≤ a) :
      (∫ y, r y * g y ∂ν) = ∫ x, f x * g (p x) ∂μ := by
    rw [← hR₀ g hg hgb]
    apply integral_congr_ae
    filter_upwards [hr.ae_eq_mk] with y hy
    change r₀ y = r y at hy
    rw [← hy]
  refine ⟨r, hr', hR, ?_⟩
  have hW : Integrable (fun y => ‖r y‖ * w y) ν :=
    hr'.norm.mul_bdd hw.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (hw₀ y)] using hb y)
  apply ae_le_of_forall_setIntegral_le hW (integrable_const C)
  intro s hs _
  let w₀ := s.indicator w
  have hw₀m : Measurable w₀ := hw.indicator hs
  have hw₀p (y : Y) : 0 ≤ w₀ y := indicator_nonneg (fun z _ => hw₀ z) y
  have hw₀b (y : Y) : w₀ y ≤ max b 0 := by
    by_cases hy : y ∈ s
    · rw [show w₀ y = w y from indicator_of_mem hy w]
      exact (hb y).trans (le_max_left _ _)
    · rw [show w₀ y = 0 from indicator_of_notMem hy w]
      exact le_max_right _ _
  let g (y : Y) := (w₀ y : ℂ) * (conj (r y) / (‖r y‖ : ℂ))
  have hg : Measurable g := (Complex.continuous_ofReal.measurable.comp hw₀m).mul
    ((Complex.continuous_conj.measurable.comp hrm).div (Complex.continuous_ofReal.measurable.comp hrm.norm))
  have hgBound (y : Y) : ‖g y‖ ≤ w₀ y := by
    change ‖(w₀ y : ℂ) * (conj (r y) / (‖r y‖ : ℂ))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀p y)]
    exact mul_le_of_le_one_right (hw₀p y) (norm_inversePhase_le (r y))
  have hPair : (∫ y, r y * g y ∂ν) = Complex.ofReal (∫ y in s, ‖r y‖ * w y ∂ν) := by
    rw [← integral_complex_ofReal, ← integral_indicator hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change r y * ((w₀ y : ℂ) * (conj (r y) / (‖r y‖ : ℂ))) = _
    rw [mul_left_comm, mul_inversePhase]
    by_cases hy : y ∈ s
    · rw [show w₀ y = w y from indicator_of_mem hy w, indicator_of_mem hy, Complex.ofReal_mul, mul_comm]
    · rw [show w₀ y = 0 from indicator_of_notMem hy w, indicator_of_notMem hy, Complex.ofReal_zero, zero_mul]
  have hAbsInt : Integrable (fun x => ‖f x‖ * w₀ (p x)) μ :=
    hf.norm.mul_bdd (c := max b 0) (hw₀m.comp hp).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hw₀p (p x))] using hw₀b (p x))
  have hUpper : ‖∫ x, f x * g (p x) ∂μ‖ ≤ ∫ x, ‖f x‖ * w₀ (p x) ∂μ :=
    norm_integral_le_of_norm_le hAbsInt (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hgBound (p x)) (norm_nonneg _))
  rw [← hR g hg ⟨max b 0, fun y => (hgBound y).trans (hw₀b y)⟩,
    hPair, Complex.norm_real, Real.norm_eq_abs] at hUpper
  exact ((le_abs_self _).trans (hUpper.trans (hDom s hs))).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])

end Langlands.HarmonicAnalysis.Distribution
