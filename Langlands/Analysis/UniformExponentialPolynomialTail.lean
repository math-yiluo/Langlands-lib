import Langlands.Analysis.FaceExponentialPolynomialTail
import Batteries.Tactic.OpenPrivate

/-! # Uniform exponential decay of polynomial-exponential tails -/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace Langlands.Analysis

open private norm_eval_le_coeffSum_mul_pow from Langlands.Analysis.FaceExponentialPolynomialTail

/-- Uniform absolute bounds at finitely many sample points yield uniform
absolute bounds on a negatively separated tail beyond the last point. -/
def UniformExponentialPolynomialTailStatement : Prop :=
  ∀ {ι A : Type*} (p : A → ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (T δ M : ℝ),
    0 < δ → 0 ≤ M → (∀ a i, (p a i).natDegree ≤ d) → (∀ i, (z i).re ≤ -δ) →
    (∀ a (j : Fin (d + 1)),
      let u := ((T + (j.val : ℝ) : ℝ) : ℂ)
      Summable (fun i => ‖(p a i).eval u * Complex.exp (z i * u)‖) ∧
      (∑' i, ‖(p a i).eval u * Complex.exp (z i * u)‖) ≤ M) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a t, T + d ≤ t →
      (Summable fun i => ‖(p a i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ∧
      (∑' i, ‖(p a i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))‖) ≤
        C * ((1 + |t|) ^ d * Real.exp (-δ * (t - (T + d))))

set_option maxHeartbeats 650000 in
theorem uniformExponentialPolynomialTail : UniformExponentialPolynomialTailStatement := by
  classical
  intro ι A p z d T δ M hδ hM hdeg hgap hsample
  let node (j : Fin (d + 1)) : ℝ := T + j.val
  let v (j : Fin (d + 1)) : ℂ := node j
  let b (j : Fin (d + 1)) := Lagrange.basis Finset.univ v j
  let B (j : Fin (d + 1)) := ∑ k ∈ Finset.range (d + 1), ‖(b j).coeff k‖
  have hB (j) : 0 ≤ B j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv : Function.Injective v := by
    intro j k hjk
    apply Fin.ext
    have hnode : node j = node k := Complex.ofReal_injective hjk
    have hcast : (j.val : ℝ) = k.val := add_left_cancel hnode
    exact_mod_cast hcast
  have hb (j : Fin (d + 1)) (t : ℝ) : ‖(b j).eval (t : ℂ)‖ ≤ B j * (1 + |t|) ^ d := by
    have hdeg : (b j).natDegree ≤ d := by
      simp [b, Lagrange.natDegree_basis hv.injOn (Finset.mem_univ j)]
    simpa [B, Real.norm_eq_abs] using norm_eval_le_coeffSum_mul_pow (b j) hdeg (t : ℂ)
  let C := ∑ j, B j * M
  refine ⟨C, Finset.sum_nonneg fun j _ => mul_nonneg (hB j) hM, fun a t ht => ?_⟩
  let F (i : ι) (u : ℝ) := (p a i).eval (u : ℂ) * Complex.exp (z i * (u : ℂ))
  let W (i : ι) := ∑ j, B j * ‖F i (node j)‖
  let rate := (1 + |t|) ^ d * Real.exp (-δ * (t - (T + d)))
  have hrate : 0 ≤ rate := by positivity
  have hWj (j : Fin (d + 1)) : Summable fun i => B j * ‖F i (node j)‖ :=
    ((hsample a j).1).mul_left _
  have hW : Summable W := summable_sum fun j _ => hWj j
  have hWC : (∑' i, W i) ≤ C := by
    rw [show (∑' i, W i) = ∑ j, ∑' i, B j * ‖F i (node j)‖ from
      Summable.tsum_finsetSum (fun j _ => hWj j)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hsample a j).2 (hB j)
  have hterm (i : ι) : ‖F i t‖ ≤ W i * rate := by
    have hdeg' : (p a i).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      simpa using (natDegree_le_iff_degree_le.mp (hdeg a i)).trans_lt
        (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) from by exact_mod_cast d.lt_succ_self)
    have hp := congrArg (eval (t : ℂ)) (Lagrange.eq_interpolate hv.injOn hdeg')
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hp
    dsimp only [F, W]
    rw [hp, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hnode : node j ≤ T + d := by
      unfold node
      gcongr
      exact Nat.le_of_lt_succ j.isLt
    have hexp : Real.exp ((z i).re * (t - node j)) ≤ Real.exp (-δ * (t - (T + d))) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (z i).re * (t - (T + d)) :=
          mul_le_mul_of_nonpos_left (sub_le_sub_left hnode t) ((hgap i).trans (by linarith))
        _ ≤ _ := mul_le_mul_of_nonneg_right (hgap i) (sub_nonneg.mpr ht)
    have hsplit : Real.exp ((z i).re * t) =
        Real.exp ((z i).re * node j) * Real.exp ((z i).re * (t - node j)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, v]
    rw [hsplit]
    calc
      _ = (‖(p a i).eval (v j)‖ * Real.exp ((z i).re * node j)) *
          (‖(b j).eval (t : ℂ)‖ * Real.exp ((z i).re * (t - node j))) := by ring
      _ ≤ (‖(p a i).eval (v j)‖ * Real.exp ((z i).re * node j)) *
          ((B j * (1 + |t|) ^ d) * Real.exp (-δ * (t - (T + d)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hb j t) hexp (Real.exp_pos _).le
            (mul_nonneg (hB j) (by positivity))) (by positivity)
      _ = _ := by unfold rate; ring
  have hsum : Summable fun i => ‖F i t‖ :=
    (hW.mul_right rate).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  refine ⟨hsum, (hsum.tsum_le_tsum hterm (hW.mul_right rate)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hWC hrate

end Langlands.Analysis
