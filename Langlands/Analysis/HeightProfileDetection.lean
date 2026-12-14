import Langlands.Analysis.HeightProfileFilter
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A functional supported at a single Laplace parameter -/

noncomputable section

set_option autoImplicit false
open MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace Langlands.Analysis

local notation "P" => smoothHeightProfiles

variable {X ι W : Type*} [MeasurableSpace X] [Fintype ι] {ν : Measure X}

/-- A diagonal Gram density at two possibly different imaginary frequencies. -/
def heightAxisDensity (u v : X → ℝ) (K : X → ℂ) (f : P) (x : X) : ℂ :=
  conj (heightProfileEval (u x * Complex.I) f * conj (heightProfileEval (v x * Complex.I) f) * K x)

variable {D : ι → P → P} {δ : ℝ} {H : ι → ℂ → ℂ} {u : X → ℝ}

theorem tendsto_integral_heightAxisDensity
    (h : ∀ i f z, heightProfileEval z (D i f) = H i z * heightProfileEval z f)
    (hb : ∀ y : ℝ, ‖heightFilterSymbol δ H (y * Complex.I)‖ ≤ 1)
    (hu : ∀ᵐ x ∂ν, ‖heightFilterSymbol δ H (u x * Complex.I)‖ < 1)
    {v : X → ℝ} {K : X → ℂ} (hi : ∀ f, Integrable (heightAxisDensity u v K f) ν) (f : P) :
    Tendsto (fun n : ℕ => ∫ x, heightAxisDensity u v K ((heightProfileFilter D δ)^[n] f) x ∂ν)
      atTop (𝓝 0) := by
  let b (x : X) := conj (heightFilterSymbol δ H (u x * Complex.I)) *
    heightFilterSymbol δ H (v x * Complex.I)
  have he (n : ℕ) (x : X) : heightAxisDensity u v K ((heightProfileFilter D δ)^[n] f) x =
      b x ^ n * heightAxisDensity u v K f x := by
    simp only [heightAxisDensity, heightProfileEval_iterate_filter D δ H h, map_mul,
      Complex.conj_conj, map_pow, b, mul_pow]
    ring
  have hlt : ∀ᵐ x ∂ν, ‖b x‖ < 1 := by
    filter_upwards [hu] with x hx
    unfold b
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans_lt hx
  rw [← integral_zero X ℂ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖heightAxisDensity u v K f x‖)
    (fun n => (hi _).aestronglyMeasurable) (hi f).norm ?_ ?_
  · intro n
    filter_upwards [hlt] with x hx
    rw [he, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)
  · filter_upwards [hlt] with x hx
    simp only [he]
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).mul_const
      (heightAxisDensity u v K f x)

variable [Fintype W] {v : W → X → ℝ} {K : W → X → ℂ} {L : P →ₗ[ℂ] ℂ}
    {ζ c : ℂ} {C : ℝ}

/-- If the continuous terms bound the functional whenever a single
weighted evaluation vanishes, then the functional kills that whole kernel. -/
theorem heightProfileFunctional_vanishes
    (h : ∀ i f z, heightProfileEval z (D i f) = H i z * heightProfileEval z f)
    (hb : ∀ y : ℝ, ‖heightFilterSymbol δ H (y * Complex.I)‖ ≤ 1)
    (hu : ∀ᵐ x ∂ν, ‖heightFilterSymbol δ H (u x * Complex.I)‖ < 1)
    (hi : ∀ w f, Integrable (heightAxisDensity u (v w) (K w) f) ν)
    (hL : ∀ i f, L (D i f) = 0)
    (hgram : ∀ f, c * heightProfileEval ζ f = 0 →
      ‖L f‖ ^ 2 ≤ C * ‖∑ w, ∫ x, heightAxisDensity u (v w) (K w) f x ∂ν‖)
    (f : P) (hf : c * heightProfileEval ζ f = 0) : L f = 0 := by
  let g (n : ℕ) := (heightProfileFilter D δ)^[n] f
  have hsum : Tendsto (fun n => ∑ w, ∫ x, heightAxisDensity u (v w) (K w) (g n) x ∂ν)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (a := fun _ : W => (0 : ℂ))
      Finset.univ (fun w _ => tendsto_integral_heightAxisDensity h hb hu (hi w) f)
  have hle : ‖L f‖ ^ 2 ≤ C * ‖(0 : ℂ)‖ := by
    refine ge_of_tendsto (hsum.norm.const_mul C) (Eventually.of_forall fun n => ?_)
    have hz : c * heightProfileEval ζ (g n) = 0 := by
      unfold g
      rw [heightProfileEval_iterate_filter D δ H h, mul_left_comm, hf, mul_zero]
    exact (apply_iterate_heightProfileFilter D δ L hL f n) ▸ hgram (g n) hz
  simpa using hle

/-- A nonzero functional annihilating the differences forces a nonzero
separate coefficient, vanishing of every difference multiplier at the pole,
and proportionality to evaluation there. -/
theorem heightProfileFunctional_detection
    (h : ∀ i f z, heightProfileEval z (D i f) = H i z * heightProfileEval z f)
    {M : ℝ} (hM : ∀ y : ℝ, ∑ i, ‖H i (y * Complex.I)‖ ^ 2 ≤ M)
    (hu : ∀ᵐ x ∂ν, ∃ i, H i (u x * Complex.I) ≠ 0)
    (hi : ∀ w f, Integrable (heightAxisDensity u (v w) (K w) f) ν)
    (hL : ∀ i f, L (D i f) = 0)
    (hgram : ∀ f, c * heightProfileEval ζ f = 0 →
      ‖L f‖ ^ 2 ≤ C * ‖∑ w, ∫ x, heightAxisDensity u (v w) (K w) f x ∂ν‖)
    {f : P} (hne : L f ≠ 0) : c ≠ 0 ∧ heightProfileEval ζ f ≠ 0 ∧
      (∀ i, H i ζ = 0) ∧ ∃ a : ℂ, L = a • heightProfileEval ζ := by
  obtain ⟨t, ht⟩ := exists_heightFilterSymbol_contraction H hM
  have hk := heightProfileFunctional_vanishes h (fun y => (ht y).1)
    (hu.mono fun x hx => (ht (u x)).2 hx) hi hL hgram
  have hn : c * heightProfileEval ζ f ≠ 0 := fun he => hne (hk f he)
  obtain ⟨hc, hf⟩ := mul_ne_zero_iff.mp hn
  refine ⟨hc, hf, fun i => ?_, L f / heightProfileEval ζ f, ?_⟩
  · have he := hk (D i f - H i ζ • f) (by simp [h])
    simpa [hL, hne] using he
  · ext g
    have he := hk (heightProfileEval ζ f • g - heightProfileEval ζ g • f) (by simp [mul_comm])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hf]
    exact (mul_comm _ _).trans (he.trans (mul_comm _ _))

end Langlands.Analysis
