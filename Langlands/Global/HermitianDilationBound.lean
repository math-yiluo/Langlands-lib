import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Large scalar dilations of compact families of Schwartz tests -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]

/-- Weighted sum of the two Schwartz seminorms controlling polynomial decay. -/
def dilationSeminorm (k l : ℕ) (φ : SchwartzMap E ℂ) : ℝ :=
  2 ^ l * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ (k + l) 0 φ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem uniform_decay (K : Set (SchwartzMap E ℂ)) (hK : IsCompact K) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ K, ∀ x : E,
      ‖x‖ ^ k * ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-(l : ℝ)) := by
  let p := dilationSeminorm (E := E) k l
  have hp : Continuous p := continuous_const.mul
    (((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (0, 0)).add
      ((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (k + l, 0)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun φ hφ x => ?_⟩
  have h := pow_mul_le_of_le_of_pow_mul_le (k := k) (l := l) (norm_nonneg x) (norm_nonneg (φ x))
    (SchwartzMap.norm_le_seminorm ℝ φ x) (SchwartzMap.norm_pow_mul_le_seminorm ℝ φ (k+l) x)
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self (p φ)).trans ((hC φ hφ).trans (le_max_left _ _))) (by positivity))

omit [BorelSpace E] in
/-- A common integrable majorant for dilations by `t ≥ 1`, including
a power of `t` when the same power of the radius is bounded below. -/
theorem exists_dilation_majorant (K : Set (SchwartzMap E ℂ)) (hK : IsCompact K) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ᵐ x ∂μ, δ ≤ ‖x‖ ^ k) :
    ∃ g : E → ℝ, Integrable g μ ∧ ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ᵐ x ∂μ, t ^ k * ‖φ (t • x)‖ ≤ g x := by
  obtain ⟨C, hC, h⟩ := uniform_decay K hK k μ.integrablePower
  refine ⟨fun x => C * (1 + ‖x‖) ^ (-(μ.integrablePower : ℝ)) / δ,
    (μ.integrable_pow_neg_integrablePower.const_mul C).div_const δ, fun φ hφ t ht => ?_⟩
  filter_upwards [hg] with x hx
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have htx : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
  rw [le_div_iff₀ hδ, mul_right_comm]
  calc
    _ ≤ t ^ k * ‖x‖ ^ k * ‖φ (t • x)‖ := by gcongr
    _ = ‖t • x‖ ^ k * ‖φ (t • x)‖ := by rw [htx, mul_pow]
    _ ≤ _ := (h φ hφ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right
        (htx.symm ▸ le_mul_of_one_le_left (norm_nonneg x) ht) _) (by simp)) hC)

/-- Uniform rapid decay for measures separated from zero. The same estimate
at exponent zero holds for every measure of temperate growth. -/
theorem integral_dilation_bound (K : Set (SchwartzMap E ℂ)) (hK : IsCompact K) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ᵐ x ∂μ, δ ≤ ‖x‖ ^ k) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t →
      Integrable (fun x => φ (t • x)) μ ∧ t ^ k * (∫ x, ‖φ (t • x)‖ ∂μ) ≤ M := by
  obtain ⟨g, hi, h⟩ := exists_dilation_majorant μ K hK k hδ hg
  refine ⟨∫ x, g x ∂μ, fun φ hφ t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hm : Continuous (fun x : E => φ (t • x)) := φ.continuous.comp (continuous_const.smul continuous_id)
  have hf : Integrable (fun x => φ (t • x)) μ := by
    apply (hi.div_const (t ^ k)).mono' hm.aestronglyMeasurable
    filter_upwards [h φ hφ t ht] with x hx
    exact (le_div_iff₀' (by positivity : 0 < t ^ k)).mpr hx
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hf.norm.const_mul _) hi (h φ hφ t ht)

/-- Combine an estimate on a homogeneous component with rapid decay on a
component supported away from zero. -/
theorem integral_dilation_bound_add (ν : Measure E) [ν.HasTemperateGrowth]
    (K : Set (SchwartzMap E ℂ)) (hK : IsCompact K) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ᵐ x ∂ν, δ ≤ ‖x‖)
    (hμ : ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t →
      t ^ k * ‖∫ x, φ (t • x) ∂μ‖ ≤ ‖∫ x, φ x ∂μ‖) :
    ∃ M : ℝ, ∀ φ ∈ K, ∀ t : ℝ, 1 ≤ t → t ^ k * ‖∫ x, φ (t • x) ∂(μ + ν)‖ ≤ M := by
  obtain ⟨M, hM⟩ := integral_dilation_bound μ K hK 0 zero_lt_one (by simp)
  obtain ⟨N, hN⟩ := integral_dilation_bound ν K hK k (pow_pos hδ k)
    (hg.mono fun x hx => pow_le_pow_left₀ hδ.le hx k)
  refine ⟨M + N, fun φ hφ t ht => ?_⟩
  have ht0 : 0 ≤ t ^ k := pow_nonneg (zero_le_one.trans ht) k
  obtain ⟨hi, hν⟩ := hN φ hφ t ht
  rw [integral_add_measure (hM φ hφ t ht).1 hi]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (hμ φ hφ t ht).trans ((norm_integral_le_integral_norm _).trans ?_)
    simpa using (hM φ hφ 1 le_rfl).2
  · exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht0).trans hν

end Langlands.Global.WeilSiegel
