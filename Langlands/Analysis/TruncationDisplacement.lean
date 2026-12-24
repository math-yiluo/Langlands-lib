import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Displacement of a projection with negligible boundary error -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology InnerProductSpace

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A tail `w` orthogonal to `S` can be approximated, with norm error `o(|t|)`,
by tails orthogonal also to the translate of `S` at time `t`. -/
def HasNegligibleBoundary (S : Submodule ℂ E) (T : ℝ → E → E) (w : E) : Prop :=
  w ∈ Sᗮ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ),
    ∃ u ∈ Sᗮ, (∀ y ∈ S, ⟪u, T t y⟫_ℂ = 0) ∧ ‖w - u‖ ≤ ε * |t|

namespace HasNegligibleBoundary

variable {S : Submodule ℂ E} {T : ℝ → E → E} {x v : E}

private theorem square_le (h : HasNegligibleBoundary S T (x - v)) (hv : v ∈ S)
    (hT : ∀ t, ‖T t v‖ = ‖v‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖T t v - v‖ ^ 2 ≤
      4 * ((⟪x, v⟫_ℂ).re - (⟪x, T t v⟫_ℂ).re) + 4 * (ε * t) ^ 2 := by
  filter_upwards [h.2 ε hε] with t ht
  obtain ⟨u, hu, htu, hnorm⟩ := ht
  have h1 := (S.mem_orthogonal' _).mp h.1 v hv
  have h2 := (S.mem_orthogonal' _).mp hu v hv
  have hb := (Complex.re_le_norm ⟪x - v - u, T t v - v⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  rw [inner_sub_right, inner_sub_left, htu v hv, sub_zero, inner_sub_left, inner_sub_left, h1, h2,
    sub_zero, sub_zero, Complex.sub_re] at hb
  rw [inner_sub_left, sub_eq_zero] at h1
  have he : (⟪x, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [h1]; exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hd := norm_sub_sq (𝕜 := ℂ) v (T t v)
  rw [norm_sub_rev, hT] at hd
  have hs := sq_nonneg (‖T t v - v‖ - 2 * ε * |t|)
  change ‖T t v - v‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, T t v⟫_ℂ).re + ‖v‖ ^ 2 at hd
  nlinarith [congrArg (fun a : ℝ => ε ^ 2 * a) (sq_abs t)]

private theorem quadratic_of_max {f : ℝ → ℝ} {A C : ℝ}
    (hf : Differentiable ℝ f) (hd : DifferentiableAt ℝ (deriv f) 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 4 * (f 0 - f t) + C * t ^ 2)
    (ha : 0 < deriv (deriv f) 0 + A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t + A / 2 * t ^ 2 := by
  have he (a : ℝ) (t : ℝ) : HasDerivAt (fun s => f s + a / 2 * s ^ 2) (deriv f t + a * t) t := by
    convert (hf t).hasDerivAt.add (((hasDerivAt_id' t).pow 2).const_mul (a / 2)) using 1
    push_cast
    ring
  have hm' : IsLocalMax (fun t => f t + (-C / 2) / 2 * t ^ 2) 0 := by
    filter_upwards [hm] with t ht
    linarith
  have hz : deriv f 0 = 0 := by simpa using hm'.hasDerivAt_eq_zero (he _ 0)
  have h2 : 0 < deriv (deriv (fun t => f t + A / 2 * t ^ 2)) 0 := by
    rw [show deriv (fun t => f t + A / 2 * t ^ 2) = _ from funext fun t => (he A t).deriv]
    change 0 < deriv (deriv f + (fun t => A * t)) 0
    rw [(hd.hasDerivAt.add ((hasDerivAt_id' (0 : ℝ)).const_mul A)).deriv, mul_one]
    exact ha
  have h0 := (he A 0).deriv
  rw [hz, mul_zero, add_zero] at h0
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 + A / 2 * (0 : ℝ) ^ 2 ≤ f t + A / 2 * t ^ 2 :=
    isLocalMin_of_deriv_deriv_pos h2 h0 (he A 0).continuousAt
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hmin

private theorem global_bound {m : ℝ → ℝ} {A : ℝ} (h0 : m 0 = 0)
    (hm : ∀ t u, m (t + u) ≤ m t + m u)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), m t ≤ A * |t|) (t : ℝ) : m t ≤ A * |t| := by
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually hl)).exists
  let u := t / (n : ℝ)
  have hb (k : ℕ) : m (k * u) ≤ (k : ℝ) * (A * |u|) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (hm _ _).trans (add_le_add ih he)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : (n : ℝ) * u = t := mul_div_cancel₀ t hn'.ne'
  have h := hb n
  rw [hu, mul_left_comm, show (n : ℝ) * |u| = |t| by rw [← hu, abs_mul, abs_of_pos hn']] at h
  exact h

/-- A bound for the summed second derivative of mixed coefficients controls
the displacement of the projection in each flow. Only the mixed coefficient
is differentiated. -/
theorem displacement {n : ℕ} {U : Fin n → ℝ → E → E} {A : ℝ}
    (h : ∀ i, HasNegligibleBoundary S (U i) (x - v)) (hv : v ∈ S)
    (h0 : ∀ i, U i 0 v = v) (hU : ∀ i t, ‖U i t v‖ = ‖v‖)
    (hm : ∀ i t u, ‖U i (t + u) v - v‖ ≤ ‖U i t v - v‖ + ‖U i u v - v‖)
    (hA : 0 < A) {f : ℝ → ℝ} (he : ∀ t, f t = ∑ i, (⟪x, U i t v⟫_ℂ).re)
    (hf : Differentiable ℝ f) (hd : DifferentiableAt ℝ (deriv f) 0)
    (ha : 0 < deriv (deriv f) 0 + A ^ 2) (i : Fin n) (t : ℝ) :
    ‖U i t v - v‖ ≤ 3 * A * |t| := by
  let ε := A / ((n : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : (n : ℝ) * ε ^ 2 ≤ A ^ 2 := by
    have hmul : ε * ((n : ℝ) + 1) = A := div_mul_cancel₀ _ (by positivity)
    calc
      _ ≤ ((n : ℝ) + 1) ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, mul_comm, hmul]
  let C := 4 * (n : ℝ) * ε ^ 2
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ‖U i s v - v‖ ^ 2 ≤ 4 * (f 0 - f s) + C * s ^ 2 := by
    filter_upwards [eventually_all.mpr (fun j => (h j).square_le hv (hU j) hε)] with s hs
    have hsum := (Finset.single_le_sum (f := fun j => ‖U j s v - v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.sum_le_sum (fun j _ => hs j))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [he, he]
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
    unfold C
    convert hsum using 1
    ring
  have hl := quadratic_of_max hf hd
    (hb.mono fun s hs => le_trans (sq_nonneg _) hs) ha
  refine global_bound (m := fun s => ‖U i s v - v‖) (by simp [h0]) (hm i) ?_ t
  filter_upwards [hb, hl] with s hs hs'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  unfold C at hs
  nlinarith [mul_le_mul_of_nonneg_right hε' (sq_nonneg s), sq_nonneg (A * s)]

end HasNegligibleBoundary
end Langlands.Analysis
