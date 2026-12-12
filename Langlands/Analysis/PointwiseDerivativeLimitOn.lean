import Langlands.Analysis.PointwiseDerivativeLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Pointwise derivative limits on open sets -/

open Filter Function Metric Set
open scoped Topology

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise limits identify the derivative on an open set when the limit function is
continuously differentiable and the limit of the derivatives is continuous there. -/
def PointwiseDerivativeLimitOnStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Prop :=
  ∀ (s : Set ℝ), IsOpen s → ∀ (f : ℕ → ℝ → E) (g h : ℝ → E),
    (∀ n, ContDiffOn ℝ 1 (f n) s) → ContDiffOn ℝ 1 g s → ContinuousOn h s →
    (∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    (∀ x ∈ s, Tendsto (fun n => deriv (f n) x) atTop (𝓝 (h x))) →
    ∀ x ∈ s, HasDerivAt g (h x) x

theorem pointwiseDerivativeLimitOn : PointwiseDerivativeLimitOnStatement (E := E) := by
  intro s hs f g h hf hg hh hlim hdlim x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let b : ContDiffBump x := ⟨ε / 2, ε, by positivity, by linarith⟩
  let u (t : ℝ) := x + b t * (t - x)
  have hu : ContDiff ℝ 1 u :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hus (t : ℝ) : u t ∈ s := by
    by_cases ht : t ∈ ball x ε
    · apply hball
      rw [mem_ball, Real.dist_eq, show u t - x = b t * (t - x) by simp [u]]
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt
        (by simpa only [mem_ball, Real.dist_eq] using ht)
    · have hbt : b t = 0 := by
        simpa only [← notMem_support, b.support_eq] using ht
      simpa only [u, hbt, zero_mul, add_zero] using hx
  have heq : u =ᶠ[𝓝 x] id := by
    filter_upwards [b.eventuallyEq_one] with t ht
    simp [u, show b t = 1 from ht]
  have heqx : u x = x := heq.eq_of_nhds
  have hdu : deriv u x = 1 :=
    ((hasDerivAt_id x).congr_of_eventuallyEq heq).deriv
  have hdiff (n : ℕ) (t : ℝ) :
      deriv (f n ∘ u) t = deriv u t • deriv (f n) (u t) := by
    have hf' := ((hf n).contDiffAt (hs.mem_nhds (hus t))).differentiableAt one_ne_zero
    have hu' := (hu.differentiable one_ne_zero).differentiableAt (x := t)
    exact (hf'.hasDerivAt.scomp t hu'.hasDerivAt).deriv
  have H := pointwiseDerivativeLimit (fun n => f n ∘ u) (g ∘ u)
    (fun t => deriv u t • h (u t))
    (fun n => (hf n).comp_contDiff hu hus) (hg.comp_contDiff hu hus)
    (hu.continuous_deriv_one.smul (hh.comp_continuous hu.continuous hus))
    (fun t => hlim (u t) (hus t))
    (fun t => by simpa only [hdiff] using (hdlim (u t) (hus t)).const_smul (deriv u t)) x
  rw [hdu, one_smul, heqx] at H
  exact H.congr_of_eventuallyEq (heq.fun_comp g).symm

end Langlands.Analysis
