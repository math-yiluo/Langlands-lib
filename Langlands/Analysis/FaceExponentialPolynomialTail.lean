import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Tails of exponential-polynomial expansions on rays -/

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis

private theorem norm_eval_le_coeffSum_mul_pow (q : ℂ[X]) {d : ℕ}
    (hq : q.natDegree ≤ d) (x : ℂ) :
    ‖q.eval x‖ ≤ (∑ j ∈ Finset.range (d + 1), ‖q.coeff j‖) * (1 + ‖x‖) ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    ‖x‖ ^ j ≤ (1 + ‖x‖) ^ j :=
      pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) j
    _ ≤ (1 + ‖x‖) ^ d := pow_le_pow_right₀ (by simp) hjd

/-- Absolute summability at `d + 1` sample points controls the sum of norms
beyond the last sample when the polynomial degrees are bounded by `d` and
the real parts of the exponents are bounded above by `-δ`. -/
def ExponentialPolynomialTailBoundStatement : Prop :=
  ∀ {ι : Type*} (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (T δ : ℝ),
    0 < δ → (∀ i, (p i).natDegree ≤ d) → (∀ i, (z i).re ≤ -δ) →
    (∀ k : Fin (d + 1), Summable fun i =>
      ‖(p i).eval (↑(T + (k.val : ℝ)) : ℂ) *
        Complex.exp (z i * (↑(T + (k.val : ℝ)) : ℂ))‖) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T + d ≤ t →
      (Summable fun i => ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ∧
      (∑' i, ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ≤
        C * ((1 + |t|) ^ d * Real.exp (-δ * (t - (T + d))))

theorem exponentialPolynomialTailBound : ExponentialPolynomialTailBoundStatement := by
  classical
  intro ι p z d T δ hδ hp hz hsamples
  let node (k : Fin (d + 1)) : ℝ := T + k.val
  let v (k : Fin (d + 1)) : ℂ := node k
  let b (k : Fin (d + 1)) := Lagrange.basis Finset.univ v k
  let B (k : Fin (d + 1)) := ∑ j ∈ Finset.range (d + 1), ‖(b k).coeff j‖
  let weight (i : ι) (k : Fin (d + 1)) :=
    ‖(p i).eval (v k) * Complex.exp (z i * v k)‖ * B k
  let W (i : ι) := ∑ k, weight i k
  have hv : Function.Injective v := by
    intro j k hjk
    apply Fin.ext
    have hnode : node j = node k := Complex.ofReal_injective hjk
    have hcast : (j.val : ℝ) = k.val := add_left_cancel hnode
    exact_mod_cast hcast
  have hb (k : Fin (d + 1)) (t : ℝ) : ‖(b k).eval (t : ℂ)‖ ≤ B k * (1 + |t|) ^ d := by
    have hdeg : (b k).natDegree ≤ d := by
      simp [b, Lagrange.natDegree_basis hv.injOn (Finset.mem_univ k)]
    simpa [B, Real.norm_eq_abs] using norm_eval_le_coeffSum_mul_pow (b k) hdeg (t : ℂ)
  have hW : Summable W := by
    exact summable_sum fun k _ => (hsamples k).mul_right (B k)
  have hW_nonneg (i : ι) : 0 ≤ W i := by
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  refine ⟨∑' i, W i, tsum_nonneg hW_nonneg, fun t ht => ?_⟩
  let rate := (1 + |t|) ^ d * Real.exp (-δ * (t - (T + d)))
  have hterm (i : ι) :
      ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖ ≤ W i * rate := by
    have hdeg : (p i).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      simpa using (natDegree_le_iff_degree_le.mp (hp i)).trans_lt
        (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) from by exact_mod_cast d.lt_succ_self)
    have hpoly := congrArg (eval (t : ℂ)) (Lagrange.eq_interpolate hv.injOn hdeg)
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hpoly
    dsimp only [W]
    rw [hpoly, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hnode : node k ≤ T + d := by
      unfold node
      gcongr
      exact Nat.le_of_lt_succ k.isLt
    have hExp :
        Real.exp ((z i).re * (t - node k)) ≤ Real.exp (-δ * (t - (T + d))) := by
      apply Real.exp_le_exp.mpr
      -- The sample lies at or before the last node.
      calc
        (z i).re * (t - node k) ≤ (z i).re * (t - (T + d)) :=
          mul_le_mul_of_nonpos_left (sub_le_sub_left hnode t) ((hz i).trans (by linarith))
        _ ≤ -δ * (t - (T + d)) := mul_le_mul_of_nonneg_right (hz i) (sub_nonneg.mpr ht)
    have hsplit :
        Real.exp ((z i).re * t) =
          Real.exp ((z i).re * node k) * Real.exp ((z i).re * (t - node k)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [weight, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, v]
    rw [hsplit]
    calc
      _ = (‖(p i).eval (v k)‖ * Real.exp ((z i).re * node k)) *
          (‖(b k).eval (t : ℂ)‖ * Real.exp ((z i).re * (t - node k))) := by ring
      _ ≤ (‖(p i).eval (v k)‖ * Real.exp ((z i).re * node k)) *
          ((B k * (1 + |t|) ^ d) * Real.exp (-δ * (t - (T + d)))) := by
        have hB : 0 ≤ B k := Finset.sum_nonneg fun j _ => norm_nonneg _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hb k t) hExp (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = _ := by unfold rate; ring
  have hs : Summable fun i => ‖(p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hW.mul_right rate)
  exact ⟨hs, by simpa only [tsum_mul_right] using hs.tsum_le_tsum hterm (hW.mul_right rate)⟩

/-- The sum over a negatively separated tail tends to zero at infinity. -/
theorem tendsto_tsum_exponentialPolynomialTail {ι : Type*} (p : ι → ℂ[X]) (z : ι → ℂ)
    (d : ℕ) (T : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ i, (p i).natDegree ≤ d) (hz : ∀ i, (z i).re ≤ -δ)
    (hs : ∀ k : Fin (d + 1), Summable fun i =>
      ‖(p i).eval (↑(T + (k.val : ℝ)) : ℂ) *
        Complex.exp (z i * (↑(T + (k.val : ℝ)) : ℂ))‖) :
    Tendsto (fun t : ℝ => ∑' i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exponentialPolynomialTailBound p z d T δ hδ hp hz hs
  have hrate : Tendsto (fun t : ℝ =>
      C * ((1 + |t|) ^ d * Real.exp (-δ * (t - (T + d))))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) δ hδ).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    have h' := (h.mul_const (Real.exp (δ * (T + d + 1)))).const_mul C
    rw [zero_mul, mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply, id_eq, Real.rpow_natCast, abs_of_nonneg ht]
    rw [mul_assoc, ← Real.exp_add, add_comm t 1]
    congr 4
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hrate
  filter_upwards [eventually_ge_atTop (T + (d : ℝ))] with t ht
  exact (norm_tsum_le_tsum_norm (hC t ht).1).trans (hC t ht).2

end Langlands.Analysis
