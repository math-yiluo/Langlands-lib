import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Exponential estimates for root characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open IsUltrametricDist

variable {E : Type*} [NormedField E] [CharZero E] [IsUltrametricDist E]
  {p : ℕ} [hprime : Fact p.Prime]

/-- Scalar domain of the exponential in Waldspurger, Appendix B, in the norm
of the splitting field. -/
def rootExpDisk (p : ℕ) (E : Type*) [NormedField E] : Set E :=
  {x | ‖x‖ ^ (p - 1) < ‖(p : E)‖}

/-- The divided difference at zero, extended by its power series at zero. -/
def rootExpSlope (x : E) : E := ∑' n : ℕ, x ^ n / ((n + 1).factorial : E)

omit [CharZero E] in
theorem norm_natCast_eq_one_of_not_dvd (hp : ‖(p : E)‖ < 1) {m : ℕ} (hm : ¬p ∣ m) :
    ‖(m : E)‖ = 1 := by
  refine le_antisymm (norm_natCast_le_one E m) (not_lt.mp fun h => ?_)
  obtain ⟨a, b, hab⟩ := (hprime.out.coprime_iff_not_dvd.mpr hm).isCoprime
  have he : (a : E) * (p : E) + (b : E) * (m : E) = 1 := by
    simpa using congrArg (Int.cast : ℤ → E) hab
  have hlt : ‖(a : E) * (p : E) + (b : E) * (m : E)‖ < 1 := by
    refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one E a)) hp
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one E b)) h
  simp only [he, norm_one, lt_self_iff_false] at hlt

private theorem rootExpSlope_bound (hp : ‖(p : E)‖ < 1) {x : E} (hx : x ∈ rootExpDisk p E) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, ‖x ^ n / ((n+1).factorial : E)‖ ≤ q ^ n := by
  let r := ‖(p : E)‖ ^ (↑(p - 1 : ℕ) : ℝ)⁻¹
  have hp₀ : 0 < ‖(p : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hprime.out.ne_zero)
  have hr : 0 < r := Real.rpow_pos_of_pos hp₀ _
  have hrp : r ^ (p - 1) = ‖(p : E)‖ :=
    Real.rpow_inv_natCast_pow hp₀.le (Nat.sub_pos_of_lt hprime.out.one_lt).ne'
  have hr₁ : r ≤ 1 := by
    by_contra! h
    exact hp.not_ge (hrp ▸ one_le_pow₀ h.le : 1 ≤ ‖(p : E)‖)
  have hxr : ‖x‖ < r := by
    apply lt_of_not_ge
    intro h
    exact (show ‖x‖ ^ (p-1) < ‖(p : E)‖ from hx).not_ge
      (hrp ▸ pow_le_pow_left₀ hr.le h (p-1))
  refine ⟨‖x‖ / r, div_nonneg (norm_nonneg _) hr.le, (div_lt_one hr).mpr hxr, fun n => ?_⟩
  rw [norm_div, norm_pow, div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos hr n)
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n+1).factorial_ne_zero p hprime.out.ne_one
  have hm₀ : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [he, padicValNat.mul (pow_ne_zero _ hprime.out.ne_zero) hm₀,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero] at hv
  rw [he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    norm_natCast_eq_one_of_not_dvd hp hm, mul_one, ← hrp, ← pow_mul]
  exact pow_le_pow_of_le_one hr.le hr₁ (Nat.le_of_lt_succ hv)

variable [CompleteSpace E]

theorem hasSum_rootExpSlope (hp : ‖(p : E)‖ < 1) {x : E} (hx : x ∈ rootExpDisk p E) :
    HasSum (fun n : ℕ => x ^ n / ((n+1).factorial : E)) (rootExpSlope x) := by
  obtain ⟨q, hq, hq₁, h⟩ := rootExpSlope_bound hp hx
  exact (Summable.of_norm_bounded (summable_geometric_of_lt_one hq hq₁) h).hasSum

theorem norm_rootExpSlope_sub_one_lt (hp : ‖(p : E)‖ < 1) {x : E}
    (hx : x ∈ rootExpDisk p E) : ‖rootExpSlope x - 1‖ < 1 := by
  obtain ⟨q, hq, hq₁, h⟩ := rootExpSlope_bound hp hx
  let f := fun n : ℕ => x ^ n / ((n+1).factorial : E)
  have hs : HasSum (fun n => f (n+1)) (rootExpSlope x - 1) := by
    rw [hasSum_nat_add_iff]
    simpa [f] using hasSum_rootExpSlope hp hx
  rw [← dist_zero_right, ← Metric.mem_ball]
  apply (isClosed_ball _ _).mem_of_tendsto hs
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Metric.mem_ball, dist_zero_right]
  obtain ⟨n, _, hn⟩ := exists_norm_finsetSum_le t (fun n => f (n+1))
  exact hn.trans_lt ((h _).trans_lt (pow_lt_one₀ hq hq₁ (Nat.succ_ne_zero n)))

theorem hasSum_root_exp (hp : ‖(p : E)‖ < 1) {x : E} (hx : ‖x‖ ^ (p - 1) < ‖(p : E)‖) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : E)) (NormedSpace.exp x) := by
  rw [NormedSpace.exp_eq_tsum_div]
  apply Summable.hasSum
  rw [← summable_nat_add_iff 1]
  simpa only [pow_succ, div_mul_eq_mul_div] using
    ((hasSum_rootExpSlope hp (x := x) hx).mul_right x).summable

theorem rootExpSlope_mul (hp : ‖(p : E)‖ < 1) {x : E} (hx : x ∈ rootExpDisk p E) :
    rootExpSlope x * x = NormedSpace.exp x - 1 := by
  have h := (hasSum_rootExpSlope hp hx).mul_right x
  apply h.unique
  simp only [div_mul_eq_mul_div, ← pow_succ]
  rw [hasSum_nat_add_iff (f := fun n : ℕ => x ^ n / (n.factorial : E)) 1]
  simpa using hasSum_root_exp hp (x := x) hx

theorem norm_exp_ratio_sub_one_lt (hp : ‖(p : E)‖ < 1) {x : E}
    (hx : x ∈ rootExpDisk p E) (hne : x ≠ 0) :
    ‖(NormedSpace.exp x - 1) / x - 1‖ < 1 := by
  rw [← rootExpSlope_mul hp hx, mul_div_cancel_right₀ _ hne]
  exact norm_rootExpSlope_sub_one_lt hp hx

theorem norm_exp_sub_one_eq (hp : ‖(p : E)‖ < 1) {x : E} (hx : ‖x‖ ^ (p - 1) < ‖(p : E)‖) :
    ‖NormedSpace.exp x - 1‖ = ‖x‖ := by
  have h := norm_rootExpSlope_sub_one_lt hp (x := x) hx
  have he : ‖rootExpSlope x‖ = 1 := by
    have hn : ‖rootExpSlope x - 1‖ < ‖(1 : E)‖ := by simpa using h
    simpa [max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm hn.ne
  rw [← rootExpSlope_mul hp (x := x) hx, norm_mul, he, one_mul]

end Langlands.Endoscopy.Weighted
