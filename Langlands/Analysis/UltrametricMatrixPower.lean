import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Powers of matrices near the identity over an ultrametric field

For square matrices over a normed field whose norm is ultrametric, with the entrywise sup norm
`Matrix.Norms.Elementwise`, the norm is submultiplicative. If `‖X‖ < 1` and `‖(m : E)‖ = 1`,
then `‖(1 + X) ^ m - 1‖ = ‖X‖`. Consequently, a matrix `g` with `‖g - 1‖ < 1` whose powers
`g ^ (p ^ a)` approach `1`, for a natural number `p` of norm one, is the identity.
-/

noncomputable section

namespace Langlands.UltrametricMatrix

open scoped Matrix.Norms.Elementwise

variable {E : Type*} [NormedField E] [IsUltrametricDist E]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The entrywise sup norm on matrices over an ultrametric field is ultrametric. -/
theorem isUltrametricDist : IsUltrametricDist (Matrix n n E) :=
  inferInstanceAs (IsUltrametricDist (n → n → E))

omit [DecidableEq n] in
/-- Over an ultrametric field, the entrywise sup norm is submultiplicative. -/
theorem norm_mul_le (A B : Matrix n n E) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have h0 : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.norm_le_iff h0]
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
    (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

omit [IsUltrametricDist E] in
/-- The identity matrix has entrywise sup norm at most one. -/
theorem norm_one_le : ‖(1 : Matrix n n E)‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- The binomial expansion to second order: `(1 + X) ^ m = 1 + m • X + X * X * Y` with
`‖Y‖ ≤ 1`, when `‖X‖ ≤ 1`. -/
theorem exists_one_add_pow (X : Matrix n n E) (hX : ‖X‖ ≤ 1) (m : ℕ) :
    ∃ Y : Matrix n n E, ‖Y‖ ≤ 1 ∧ (1 + X) ^ m = 1 + m • X + X * X * Y := by
  have := isUltrametricDist (E := E) (n := n)
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Y, hY, h⟩ := ih
    refine ⟨m • (1 : Matrix n n E) + Y + Y * X, ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hY)) ?_)
      · rw [← Nat.cast_smul_eq_nsmul E, norm_smul]
        calc ‖(m : E)‖ * ‖(1 : Matrix n n E)‖ ≤ 1 * 1 :=
              mul_le_mul (IsUltrametricDist.norm_natCast_le_one E m) norm_one_le
                (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · calc ‖Y * X‖ ≤ ‖Y‖ * ‖X‖ := norm_mul_le Y X
          _ ≤ 1 * 1 := mul_le_mul hY hX (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    · rw [pow_succ, h, succ_nsmul]
      noncomm_ring

/-- If `‖X‖ < 1` and `‖(m : E)‖ = 1`, then `‖(1 + X) ^ m - 1‖ = ‖X‖`. -/
theorem norm_one_add_pow_sub_one (X : Matrix n n E) (hX : ‖X‖ < 1) {m : ℕ}
    (hm : ‖(m : E)‖ = 1) : ‖(1 + X) ^ m - 1‖ = ‖X‖ := by
  have := isUltrametricDist (E := E) (n := n)
  obtain ⟨Y, hY, h⟩ := exists_one_add_pow X hX.le m
  have hsub : (1 + X) ^ m - 1 = m • X + X * X * Y := by
    rw [h]
    abel
  rw [hsub]
  have h1 : ‖m • X‖ = ‖X‖ := by
    rw [← Nat.cast_smul_eq_nsmul E, norm_smul, hm, one_mul]
  rcases (norm_nonneg X).eq_or_lt with h0 | hpos
  · have hX0 : X = 0 := norm_eq_zero.mp h0.symm
    subst hX0
    simp
  · have h2 : ‖X * X * Y‖ < ‖X‖ := by
      calc ‖X * X * Y‖ ≤ ‖X * X‖ * ‖Y‖ := norm_mul_le _ _
        _ ≤ ‖X‖ * ‖X‖ * 1 := by
          gcongr
          exact norm_mul_le _ _
        _ = ‖X‖ * ‖X‖ := mul_one _
        _ < ‖X‖ := mul_lt_of_lt_one_right hpos hX
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne'), h1,
      max_eq_left h2.le]

/-- A matrix `g` with `‖g - 1‖ < 1` such that `g ^ (p ^ a)` comes arbitrarily close to `1`, for
a natural number `p` with `‖(p : E)‖ = 1`, is the identity. -/
theorem eq_one_of_forall_exists_norm_pow_sub_one_lt (g : Matrix n n E) (hg : ‖g - 1‖ < 1)
    {p : ℕ} (hp : ‖(p : E)‖ = 1) (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, ‖g ^ (p ^ a) - 1‖ < ε) :
    g = 1 := by
  have key : ∀ a : ℕ, ‖g ^ (p ^ a) - 1‖ = ‖g - 1‖ := by
    intro a
    have hpa : ‖((p ^ a : ℕ) : E)‖ = 1 := by
      rw [Nat.cast_pow, norm_pow, hp, one_pow]
    have := norm_one_add_pow_sub_one (g - 1) hg hpa
    rwa [add_sub_cancel] at this
  by_contra hne
  have hpos : 0 < ‖g - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨a, ha⟩ := h _ hpos
  rw [key] at ha
  exact lt_irrefl _ ha

end Langlands.UltrametricMatrix
