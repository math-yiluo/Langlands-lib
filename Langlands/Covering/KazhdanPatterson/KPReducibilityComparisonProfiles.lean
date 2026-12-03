import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Langlands.Combinatorics.FinIndexSum

/-! # Exponents in the comparison of two positive reducibility points -/

open scoped BigOperators

namespace Langlands.KazhdanPatterson

/-- The labels `[a, k, k - 1, …, 0]` in units of the smaller positive step. -/
noncomputable def reducibilityComparisonWord (k : ℕ) (a : ℝ) (i : Fin (k + 2)) : ℝ :=
  if i = 0 then a else (k : ℝ) + 1 - i.val

@[simp]
theorem reducibilityComparisonWord_zero (k : ℕ) (a : ℝ) :
    reducibilityComparisonWord k a 0 = a := by
  simp [reducibilityComparisonWord]

@[simp]
theorem reducibilityComparisonWord_succ (k : ℕ) (a : ℝ) (i : Fin (k + 1)) :
    reducibilityComparisonWord k a i.succ = (k : ℝ) - i.val := by
  simp only [reducibilityComparisonWord, Fin.succ_ne_zero, ite_false, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  ring

@[simp]
theorem reducibilityComparisonWord_last (k : ℕ) (a : ℝ) :
    reducibilityComparisonWord k a (Fin.last (k + 1)) = 0 := by
  rw [← Fin.succ_last, reducibilityComparisonWord_succ, Fin.val_last, sub_self]

/-- The common shift that makes the sum of the exponent labels zero. -/
noncomputable def reducibilityComparisonMean (k : ℕ) (a : ℝ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + 1) / 2 + a) / ((k : ℝ) + 2)

/-- The word read in order `p` preserves the order of `[k, …, 0]` and places `a` before `0`. -/
def IsReducibilityComparisonShuffle {k : ℕ} (p : Equiv.Perm (Fin (k + 2))) : Prop :=
  StrictMono (fun i : Fin (k + 1) => p.symm i.succ) ∧
    p.symm 0 < p.symm (Fin.last (k + 1))

/-- The intervals `(k, k+1]` with `k ≥ 1` cover the ratios strictly greater than one. -/
theorem exists_reducibilityComparison_interval {a : ℝ} (ha : 1 < a) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < a ∧ a ≤ (k : ℝ) + 1 := by
  let k := ⌈a⌉₊ - 1
  have hceil : 1 < ⌈a⌉₊ := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using ha)
  have hk : k + 1 = ⌈a⌉₊ := by dsimp [k]; omega
  have hka : k < ⌈a⌉₊ := by omega
  have hUpper := Nat.le_ceil a
  rw [← hk, Nat.cast_add, Nat.cast_one] at hUpper
  exact ⟨k, by omega, Nat.lt_ceil.mp hka, hUpper⟩

/-- The sum of the labels is the triangular sum of the string plus the inserted label. -/
theorem sum_reducibilityComparisonWord (k : ℕ) (a : ℝ) :
    (∑ i : Fin (k + 2), reducibilityComparisonWord k a i) =
      (k : ℝ) * ((k : ℝ) + 1) / 2 + a := by
  rw [Fin.sum_univ_succ, reducibilityComparisonWord_zero]
  simp only [reducibilityComparisonWord_succ, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Classification.sum_fin_val_real, Nat.cast_add, Nat.cast_one]
  ring

/-- Centering the labels by their mean gives total sum zero in every order. -/
theorem sum_reducibilityComparisonWord_centered {k : ℕ} (a : ℝ)
    (p : Equiv.Perm (Fin (k + 2))) :
    (∑ i, (reducibilityComparisonWord k a (p i) - reducibilityComparisonMean k a)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp p (reducibilityComparisonWord k a),
    sum_reducibilityComparisonWord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_ofNat, reducibilityComparisonMean]
  rw [mul_comm ((k : ℝ) + 2), div_mul_cancel₀ _ (by positivity), sub_self]

/-- The label `0` is last in every permitted shuffle. -/
theorem IsReducibilityComparisonShuffle.apply_last {k : ℕ}
    {p : Equiv.Perm (Fin (k + 2))} (hp : IsReducibilityComparisonShuffle p) :
    p (Fin.last (k + 1)) = Fin.last (k + 1) := by
  have hmax : ∀ i, p.symm i ≤ p.symm (Fin.last (k + 1)) := by
    intro i
    refine Fin.cases hp.2.le (fun j => ?_) i
    rw [← Fin.succ_last]
    exact hp.1.monotone (Fin.le_last j)
  have h := hmax (p (Fin.last (k + 1)))
  rw [p.symm_apply_apply] at h
  exact p.symm.injective (by rw [p.symm_apply_apply]; exact h.antisymm (Fin.le_last _))

private theorem le_position_of_strictMono_succ {k : ℕ}
    {p : Equiv.Perm (Fin (k + 2))}
    (hp : StrictMono (fun i : Fin (k + 1) => p.symm i.succ)) (j : Fin (k + 1)) :
    j.val ≤ (p.symm j.succ).val := by
  induction j using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := hp (Fin.castSucc_lt_succ (i := j))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

private theorem reducibilityComparisonWord_le_top {k : ℕ} {a : ℝ}
    (ha : (k : ℝ) ≤ a) (i : Fin (k + 2)) :
    reducibilityComparisonWord k a i ≤ a := by
  refine Fin.cases (by simp) (fun j => ?_) i
  rw [reducibilityComparisonWord_succ]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans ha

private theorem le_reducibilityComparisonWord_of_shuffle {k : ℕ} {a : ℝ}
    {p : Equiv.Perm (Fin (k + 2))} (ha : (k : ℝ) ≤ a)
    (hp : IsReducibilityComparisonShuffle p) (i : Fin (k + 2)) :
    (k : ℝ) - i.val ≤ reducibilityComparisonWord k a (p i) := by
  by_cases hi : p i = 0
  · rw [hi, reducibilityComparisonWord_zero]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans ha
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hpos := le_position_of_strictMono_succ hp.1 j
  rw [hj, p.symm_apply_apply] at hpos
  rw [← hj, reducibilityComparisonWord_succ]
  exact sub_le_sub_left (by exact_mod_cast hpos) _

/-- For a ratio strictly between `k` and `k+1`, the centered exponent labels
have strictly positive sums over all nonempty proper prefixes of each permitted shuffle. -/
theorem sum_reducibilityComparisonWord_centered_prefix_pos {k j : ℕ} {a : ℝ}
    {p : Equiv.Perm (Fin (k + 2))} (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1)
    (hp : IsReducibilityComparisonShuffle p) (hj₀ : 0 < j) (hj : j < k + 2) :
    0 < ∑ i : Fin j, (reducibilityComparisonWord k a (p (Fin.castLE hj.le i)) -
      reducibilityComparisonMean k a) := by
  let e := reducibilityComparisonMean k a
  have hDen : 0 < (k : ℝ) + 2 := by positivity
  have he : e < ((k : ℝ) + 1) / 2 := by
    change ((k : ℝ) * ((k : ℝ) + 1) / 2 + a) / ((k : ℝ) + 2) < ((k : ℝ) + 1) / 2
    apply (div_lt_iff₀ hDen).mpr
    linarith
  change 0 < ∑ i : Fin j, (reducibilityComparisonWord k a (p (Fin.castLE hj.le i)) - e)
  by_cases hjk : j ≤ k
  · have hbound :
        (∑ i : Fin j, ((k : ℝ) - i.val - e)) ≤
          ∑ i : Fin j, (reducibilityComparisonWord k a (p (Fin.castLE hj.le i)) - e) :=
      Finset.sum_le_sum fun i _ =>
        sub_le_sub_right (le_reducibilityComparisonWord_of_shuffle ha.le hp (Fin.castLE hj.le i)) e
    apply lt_of_lt_of_le _ hbound
    have hsum : (∑ i : Fin j, ((k : ℝ) - i.val - e)) =
        (j : ℝ) * ((k : ℝ) - ((j : ℝ) - 1) / 2 - e) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Classification.sum_fin_val_real]
      ring
    rw [hsum]
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact mul_pos (by exact_mod_cast hj₀) (by linarith)
  · have hj' : j = k + 1 := by omega
    subst j
    have hsum := sum_reducibilityComparisonWord_centered a p
    rw [Fin.sum_univ_castSucc, hp.apply_last, reducibilityComparisonWord_last] at hsum
    change (∑ i : Fin (k + 1), (reducibilityComparisonWord k a (p i.castSucc) - e)) +
      (0 - e) = 0 at hsum
    have ha₀ : 0 < a := (Nat.cast_nonneg k).trans_lt ha
    have he₀ : 0 < e := by
      unfold e reducibilityComparisonMean
      positivity
    change 0 < ∑ i : Fin (k + 1), (reducibilityComparisonWord k a (p i.castSucc) - e)
    linarith

/-- For a ratio strictly between `k` and `k+1`, reading a permitted centered shuffle
backwards and negating its labels gives no permutation of the centered labels. -/
theorem not_reducibilityComparisonWord_centered_rev_neg {k : ℕ} {a : ℝ}
    {p q : Equiv.Perm (Fin (k + 2))} (hk : 0 < k) (ha : (k : ℝ) < a)
    (ha' : a < (k : ℝ) + 1) (hp : IsReducibilityComparisonShuffle p) :
    ¬ ∀ i, reducibilityComparisonWord k a (q i) - reducibilityComparisonMean k a =
      -(reducibilityComparisonWord k a (p i.rev) - reducibilityComparisonMean k a) := by
  let e := reducibilityComparisonMean k a
  have hDen : 0 < (k : ℝ) + 2 := by positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hGap := mul_pos hk' (sub_pos.mpr ha')
  have he : a < 2 * e := by
    have hMean : e * ((k : ℝ) + 2) = (k : ℝ) * ((k : ℝ) + 1) / 2 + a :=
      div_mul_cancel₀ _ hDen.ne'
    apply (mul_lt_mul_iff_left₀ hDen).mp
    rw [mul_assoc, hMean]
    linarith
  intro h
  have hfirst := h 0
  rw [Fin.rev_zero, hp.apply_last, reducibilityComparisonWord_last] at hfirst
  have hmax := reducibilityComparisonWord_le_top ha.le (q 0)
  change reducibilityComparisonWord k a (q 0) - e = -(0 - e) at hfirst
  linarith

end Langlands.KazhdanPatterson
