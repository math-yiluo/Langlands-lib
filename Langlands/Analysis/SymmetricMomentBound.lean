import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A norm bound from dyadic moments of a symmetric operator -/

open Filter
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

universe u

/-- A geometric bound on the positive even dyadic moments of a vector for a symmetric
operator bounds the norm of the operator on that vector. -/
def SymmetricMomentBoundStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E), A.IsSymmetric → ∀ (v : E) (b D : ℝ), 0 ≤ b →
      (∀ n : ℕ, ‖⟪v, (A ^ (2 ^ (n + 1) : ℕ)) v⟫_ℂ‖ ≤ D * b ^ (2 ^ (n + 1) : ℕ)) →
        ‖A v‖ ≤ b * ‖v‖

theorem symmetricMomentBound : SymmetricMomentBoundStatement.{u} := by
  intro E _ _ A hA v b D hb hmoments
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r (n : ℕ) := ‖(A ^ (2 ^ n : ℕ)) v‖
  let a := ‖A v‖ / ‖v‖
  have hmoment (n : ℕ) : r n ^ 2 = ‖⟪v, (A ^ (2 ^ (n + 1) : ℕ)) v⟫_ℂ‖ := by
    rw [pow_succ (2 : ℕ) n, pow_mul, pow_two (A ^ (2 ^ n : ℕ)), Module.End.mul_apply,
      ← (hA.pow (2 ^ n)) v ((A ^ (2 ^ n : ℕ)) v), inner_self_eq_norm_sq_to_K,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hstep (n : ℕ) : r n ^ 2 ≤ ‖v‖ * r (n + 1) := by
    rw [hmoment]
    exact norm_inner_le_norm _ _
  have ha (n : ℕ) : a ^ (2 ^ n : ℕ) ≤ r n / ‖v‖ := by
    induction n with
    | zero => simp [a, r]
    | succ n ih =>
      rw [pow_succ (2 : ℕ) n, pow_mul]
      refine (pow_le_pow_left₀ (pow_nonneg (div_nonneg (norm_nonneg _) hvpos.le) _) ih 2).trans ?_
      rw [div_pow, div_le_div_iff₀ (pow_pos hvpos _) hvpos]
      calc
        r n ^ 2 * ‖v‖ ≤ (‖v‖ * r (n + 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hstep n) hvpos.le
        _ = r (n + 1) * ‖v‖ ^ 2 := by ring
  have hgrowth (n : ℕ) :
      a ^ (2 ^ (n + 1) : ℕ) ≤ (D / ‖v‖ ^ 2) * b ^ (2 ^ (n + 1) : ℕ) := by
    calc
      a ^ (2 ^ (n + 1) : ℕ) = (a ^ (2 ^ n : ℕ)) ^ 2 := by rw [pow_succ (2 : ℕ) n, pow_mul]
      _ ≤ (r n / ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (div_nonneg (norm_nonneg _) hvpos.le) _) (ha n) 2
      _ = r n ^ 2 / ‖v‖ ^ 2 := div_pow _ _ _
      _ ≤ (D * b ^ (2 ^ (n + 1) : ℕ)) / ‖v‖ ^ 2 :=
        div_le_div_of_nonneg_right (by rw [hmoment]; exact hmoments n) (sq_nonneg _)
      _ = (D / ‖v‖ ^ 2) * b ^ (2 ^ (n + 1) : ℕ) := by ring
  apply (div_le_iff₀ hvpos).mp
  change a ≤ b
  by_contra! hab
  rcases hb.eq_or_lt with rfl | hbpos
  · have hz : a ^ 2 ≤ 0 := by simpa using hgrowth 0
    exact (not_le_of_gt (pow_pos hab 2)) hz
  · have hratio : 1 < a / b := (one_lt_div hbpos).mpr hab
    have hbound (n : ℕ) : (a / b) ^ (2 ^ (n + 1) : ℕ) ≤ D / ‖v‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hbpos _)]
      exact hgrowth n
    have hlim : Tendsto (fun n : ℕ => (a / b) ^ (2 ^ (n + 1) : ℕ)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hratio).comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
          (tendsto_add_atTop_nat 1))
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (D / ‖v‖ ^ 2)).exists
    exact (not_lt_of_ge (hbound n)) hn

end Langlands.Analysis
