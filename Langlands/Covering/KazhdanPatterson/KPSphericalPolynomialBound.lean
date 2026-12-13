import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Polynomial Filter Topology

/-- The discrepancy between an absolutely convergent sum and one distinguished
term, tested by polynomials in a bounded real coordinate, is dominated by an
atomless measure independent of the polynomial. -/
def KPSphericalPolynomialBound {I : Type} (x : I → ℝ) (t : ℝ) (c : I → ℂ) (b : ℂ) : Prop :=
  Summable c ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ Q : ℝ[X], ‖(∑' i, Q.eval (x i) • c i) - Q.eval t • b‖ ≤ ∫ a, ‖Q.eval a‖ ∂μ

/-- A polynomial of height one at `y` on the unit interval. -/
def kpSphericalPeak (y : ℝ) : ℝ[X] := 1 - (X - C y) ^ 2

theorem kpSphericalPeak_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : (kpSphericalPeak y).eval x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [kpSphericalPeak, eval_sub, eval_one, eval_pow, eval_X, eval_C, Set.mem_Icc]
  constructor
  · nlinarith [hx.1, hx.2, hy.1, hy.2]
  · linarith [sq_nonneg (x - y)]

@[simp] theorem kpSphericalPeak_eq_one {x y : ℝ} : (kpSphericalPeak y).eval x = 1 ↔ x = y := by
  simp [kpSphericalPeak, sub_eq_zero]

private theorem lim_peak {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    Tendsto (fun n : ℕ => (kpSphericalPeak y).eval x ^ n • c) atTop
      (𝓝 (if x = y then c else 0)) := by
  by_cases h : x = y
  · simp [kpSphericalPeak, h]
  · have hb := kpSphericalPeak_mem hx hy
    have hl := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1
      (lt_of_le_of_ne hb.2 (mt kpSphericalPeak_eq_one.mp h))
    simpa [h] using hl.smul (tendsto_const_nhds (x := c))

private theorem lim_peak_integral {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : ∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ∫ a, ‖(kpSphericalPeak y ^ n).eval a‖ ∂μ) atTop (𝓝 0) := by
  have hne : ∀ᵐ a ∂μ, a ≠ y := by
    simp [ae_iff]
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (kpSphericalPeak y ^ n).continuous.norm.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hm] with a ha
    have hb := kpSphericalPeak_mem ha hy
    simp only [eval_pow, norm_pow, Real.norm_of_nonneg hb.1]
    exact pow_le_one₀ hb.1 hb.2
  · filter_upwards [hm, hne] with a ha hne'
    have hb := kpSphericalPeak_mem ha hy
    have hl := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1
      (lt_of_le_of_ne hb.2 (mt kpSphericalPeak_eq_one.mp hne'))
    simpa only [eval_pow, norm_zero] using hl.norm

/-- A discrete sum satisfying the atomless bound agrees with the distinguished
term after summing over all fibres of the chosen coordinate. -/
theorem KPSphericalPolynomialBound.hasSum {I : Type} {x : I → ℝ} {t : ℝ} {c : I → ℂ} {b : ℂ}
    (h : KPSphericalPolynomialBound x t c b) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasSum c b := by
  classical
  obtain ⟨hc, μ, hμ, hna, hm, hQ⟩ := h
  have hf (y : ℝ) : (∑' i : x ⁻¹' {y}, c i.val) = if t = y then b else 0 := by
    rw [tsum_subtype]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · have hlim : Tendsto (fun n : ℕ => ∑' i, (kpSphericalPeak y).eval (x i) ^ n • c i)
          atTop (𝓝 (∑' i, (x ⁻¹' {y}).indicator c i)) := by
        refine tendsto_tsum_of_dominated_convergence hc.norm ?_ (Eventually.of_forall ?_)
        · intro i
          simpa only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff] using
            lim_peak (hx i) hy (c i)
        · intro n i
          have hb := kpSphericalPeak_mem (hx i) hy
          rw [norm_smul, norm_pow, Real.norm_of_nonneg hb.1]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.1 hb.2)
      apply sub_eq_zero.mp
      refine tendsto_nhds_unique (hlim.sub (lim_peak ht hy b)) ?_
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun n => norm_nonneg _) ?_ (lim_peak_integral hm hy)
      intro n
      simpa only [eval_pow] using hQ (kpSphericalPeak y ^ n)
    · have hty : t ≠ y := fun e => hy (e ▸ ht)
      have hxy (i : I) : x i ≠ y := fun e => hy (e ▸ hx i)
      simp [hty, hxy]
  have he := hc.hasSum.tsum_fiberwise x
  simp_rw [hf] at he
  have hb : (∑' i, c i) = b := by simpa using he.tsum_eq.symm
  exact hb ▸ hc.hasSum

end Langlands.KazhdanPatterson
