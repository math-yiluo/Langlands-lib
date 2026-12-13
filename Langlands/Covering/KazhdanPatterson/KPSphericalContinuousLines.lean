import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Polynomial Filter
open scoped ENNReal

/-- Every fibre of a nonconstant affine rescaling of a cosine on a spectral line
is contained in two arithmetic progressions. -/
theorem countable_cosine_fibre {B ω : ℝ} (hB : B ≠ 0) (hω : ω ≠ 0) (A δ y : ℝ) :
    Set.Countable {s : ℝ | A + B * Real.cos (ω * s + δ) = y} := by
  by_cases h : ∃ t : ℝ, A + B * Real.cos (ω * t + δ) = y
  · obtain ⟨t, ht⟩ := h
    let r : ℝ → ℤ → ℝ := fun u k => (2 * k * Real.pi + u - δ) / ω
    apply ((Set.countable_range (r (ω * t + δ))).union
      (Set.countable_range (r (-(ω * t + δ))))).mono
    intro s hs
    have he := mul_left_cancel₀ hB (add_left_cancel (ht.trans hs.symm))
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp he
    · left
      exact ⟨k, (div_eq_iff hω).mpr (by linarith)⟩
    · right
      exact ⟨k, (div_eq_iff hω).mpr (by linarith)⟩
  · convert Set.countable_empty (α := ℝ) using 1
    exact Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp h)

/-- A sum of spectral lines with integrable densities gives a common atomless
majorant for all polynomial tests when the coordinate fibres are null. -/
theorem exists_polynomial_majorant_of_lines {I L : Type} {x : I → ℝ} {t : ℝ}
    {c : I → ℂ} {b : ℂ} (u : L → ℝ → ℝ) (d : L → ℝ → ℂ)
    (hu : ∀ l, Measurable (u l)) (hr : ∀ l s, u l s ∈ Set.Icc (0 : ℝ) 1)
    (hn : ∀ l y, volume {s | u l s = y} = 0)
    (hd : ∀ l, Integrable (d l)) (hs : Summable fun l => ∫ s, ‖d l s‖)
    (he : ∀ Q : ℝ[X], HasSum (fun l => ∫ s, Q.eval (u l s) • d l s)
      ((∑' i, Q.eval (x i) • c i) - Q.eval t • b)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ Q : ℝ[X], ‖(∑' i, Q.eval (x i) • c i) - Q.eval t • b‖ ≤ ∫ a, ‖Q.eval a‖ ∂μ := by
  let ν : L → Measure ℝ := fun l =>
    (volume.withDensity (fun s => ‖d l s‖ₑ)).map (u l)
  have hf : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have heq (l : L) : ν l Set.univ = ENNReal.ofReal (∫ s, ‖d l s‖) := by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hd l)]
      simp only [ν, Measure.map_apply (hu l) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [heq]
    exact hs.tsum_ofReal_lt_top
  have ha : NullSingletonClass (Measure.sum ν) := by
    constructor
    intro y
    rw [Measure.sum_apply _ (measurableSet_singleton y)]
    apply ENNReal.tsum_eq_zero.mpr
    intro l
    dsimp [ν]
    rw [Measure.map_apply (hu l) (measurableSet_singleton y)]
    exact withDensity_absolutelyContinuous _ _ (hn l y)
  have hm : ∀ᵐ a ∂Measure.sum ν, a ∈ Set.Icc (0 : ℝ) 1 := by
    apply (Measure.ae_sum_iff' measurableSet_Icc).mpr
    intro l
    exact (ae_map_iff (hu l).aemeasurable measurableSet_Icc).mpr (ae_of_all _ (hr l))
  refine ⟨Measure.sum ν, hf, ha, hm, fun Q => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) Q.continuous.continuousOn
  have hQ : Integrable (fun a => ‖Q.eval a‖) (Measure.sum ν) := by
    apply (integrable_const C).mono' Q.continuous.norm.aestronglyMeasurable
    filter_upwards [hm] with a ha'
    rw [norm_norm]
    exact hC a ha'
  refine (he Q).norm_le_of_bounded (hasSum_integral_measure hQ) ?_
  intro l
  apply (norm_integral_le_integral_norm _).trans
  dsimp only [ν]
  rw [integral_map (hu l).aemeasurable Q.continuous.norm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (hd l).aestronglyMeasurable.enorm
      (ae_of_all _ fun _ => enorm_lt_top)]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun s => by
    simp only [norm_smul, toReal_enorm, smul_eq_mul, mul_comm]))

/-- Polynomial testing on affine cosine coordinates along the continuous spectrum. -/
theorem exists_polynomial_majorant_of_cosine {I L : Type} {x : I → ℝ} {t : ℝ}
    {c : I → ℂ} {b : ℂ} (u : L → ℝ → ℝ) (d : L → ℝ → ℂ)
    (hu : ∀ l, ∃ A B ω δ : ℝ, B ≠ 0 ∧ ω ≠ 0 ∧
      ∀ s, u l s = A + B * Real.cos (ω * s + δ))
    (hr : ∀ l s, u l s ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ l, Integrable (d l)) (hs : Summable fun l => ∫ s, ‖d l s‖)
    (he : ∀ Q : ℝ[X], HasSum (fun l => ∫ s, Q.eval (u l s) • d l s)
      ((∑' i, Q.eval (x i) • c i) - Q.eval t • b)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ Q : ℝ[X], ‖(∑' i, Q.eval (x i) • c i) - Q.eval t • b‖ ≤ ∫ a, ‖Q.eval a‖ ∂μ := by
  refine exists_polynomial_majorant_of_lines u d ?_ hr ?_ hd hs he
  · intro l
    obtain ⟨A, B, ω, δ, -, -, h⟩ := hu l
    rw [funext h]
    fun_prop
  · intro l y
    obtain ⟨A, B, ω, δ, hB, hω, h⟩ := hu l
    rw [funext h]
    exact (countable_cosine_fibre hB hω A δ y).measure_zero _

/-- The discrepancy on products of spherical polynomials is a sum over continuous
lines. Only the distinguished coordinate is required to have cosine form. -/
def KPSphericalLineComparison {I W : Type} (x : I → W → ℝ) (t : W → ℝ) (w₀ : W)
    (c : I → ℂ) (b : ℂ) : Prop :=
  Summable c ∧ ∃ (L : Type) (u : L → ℝ → W → ℝ) (d : L → ℝ → ℂ),
    (∀ l w, Measurable fun s => u l s w) ∧
    (∀ l s w, u l s w ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ l, ∃ A B ω δ : ℝ, B ≠ 0 ∧ ω ≠ 0 ∧
      ∀ s, u l s w₀ = A + B * Real.cos (ω * s + δ)) ∧
    (∀ l, Integrable (d l)) ∧ (Summable fun l => ∫ s, ‖d l s‖) ∧
    ∀ (T : Finset W) (R : W → ℝ[X]),
      HasSum (fun l => ∫ s, (∏ w ∈ T, (R w).eval (u l s w)) • d l s)
        ((∑' i, (∏ w ∈ T, (R w).eval (x i w)) • c i) - (∏ w ∈ T, (R w).eval (t w)) • b)

private theorem polynomial_product_insert {W : Type} (w₀ : W) (T : Finset W)
    (R : W → ℝ[X]) (Q : ℝ[X]) : ∃ (T' : Finset W) (R' : W → ℝ[X]),
    ∀ y : W → ℝ, (∏ w ∈ T', (R' w).eval (y w)) =
      Q.eval (y w₀) * (∏ w ∈ T, (R w).eval (y w)) := by
  classical
  by_cases h : w₀ ∈ T
  · refine ⟨T, Function.update R w₀ (Q * R w₀), fun y => ?_⟩
    rw [← T.mul_prod_erase _ h, Function.update_self, eval_mul, mul_assoc,
      ← T.mul_prod_erase (fun w => (R w).eval (y w)) h]
    congr 2
    apply Finset.prod_congr rfl
    intro w hw
    rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
  · refine ⟨insert w₀ T, Function.update R w₀ Q, fun y => ?_⟩
    rw [Finset.prod_insert h, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [Function.update_of_ne (show w ≠ w₀ from fun he => h (he ▸ hw))]

/-- The same line densities suffice after polynomial weighting at any finite
set of places, including the distinguished place. -/
theorem KPSphericalLineComparison.bound {I W : Type} {x : I → W → ℝ} {t : W → ℝ}
    {w₀ : W} {c : I → ℂ} {b : ℂ} (h : KPSphericalLineComparison x t w₀ c b)
    (hx : ∀ i w, x i w ∈ Set.Icc (0 : ℝ) 1) (T : Finset W) (R : W → ℝ[X]) :
    let c' := fun i => (∏ w ∈ T, (R w).eval (x i w)) • c i
    let b' := (∏ w ∈ T, (R w).eval (t w)) • b
    Summable c' ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ Q : ℝ[X], ‖(∑' i, Q.eval (x i w₀) • c' i) - Q.eval (t w₀) • b'‖ ≤ ∫ a, ‖Q.eval a‖ ∂μ := by
  dsimp only
  obtain ⟨hc, L, u, d, hm, hr, hu, hd, hs, he⟩ := h
  let P (y : W → ℝ) := ∏ w ∈ T, (R w).eval (y w)
  have hP : Continuous P := continuous_finsetProd _ fun w _ =>
    (R w).continuous.comp (continuous_apply w)
  obtain ⟨C, hC⟩ := (isCompact_univ (X := W → Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (hP.comp (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w))).continuousOn
  have hbound (y : W → ℝ) (hy : ∀ w, y w ∈ Set.Icc (0 : ℝ) 1) : ‖P y‖ ≤ C :=
    hC (fun w => ⟨y w, hy w⟩) (Set.mem_univ _)
  let D (l : L) (s : ℝ) := P (u l s) • d l s
  have hD (l : L) (s : ℝ) : ‖D l s‖ ≤ C * ‖d l s‖ := by
    dsimp only [D]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound _ (hr l s)) (norm_nonneg _)
  have hi (l : L) : Integrable (D l) := by
    have hmeas : Measurable fun s => P (u l s) := by
      dsimp [P]
      exact Finset.measurable_prod _ fun w _ => (R w).continuous.measurable.comp (hm l w)
    exact ((hd l).norm.const_mul C).mono' (hmeas.aestronglyMeasurable.smul
      (hd l).aestronglyMeasurable) (ae_of_all _ (hD l))
  constructor
  · apply Summable.of_norm_bounded (hc.norm.mul_left C)
    intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound _ (hx i)) (norm_nonneg _)
  refine exists_polynomial_majorant_of_cosine (fun l s => u l s w₀) D hu
    (fun l s => hr l s w₀) hi ?_ ?_
  · apply Summable.of_nonneg_of_le (fun l => integral_nonneg fun s => norm_nonneg _) _
      (hs.mul_left C)
    intro l
    rw [← integral_const_mul]
    exact integral_mono (hi l).norm ((hd l).norm.const_mul C) (hD l)
  · intro Q
    obtain ⟨T', R', h'⟩ := polynomial_product_insert w₀ T R Q
    have H := he T' R'
    simp_rw [h', mul_smul] at H
    exact H

end Langlands.KazhdanPatterson
