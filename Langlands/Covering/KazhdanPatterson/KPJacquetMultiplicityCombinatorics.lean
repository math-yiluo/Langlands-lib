import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic

/-! # A support comparison for the Jacquet multiplicity-one criterion -/

open scoped BigOperators

namespace Langlands.KazhdanPatterson

variable {α : Type*} {k : ℕ}

/-- The portion of an inducing block's support allocated to later output blocks. -/
def jacquetSupportTail (parts : Fin k → Fin k → Multiset α) (i : Fin k) : Multiset α :=
  ∑ j ∈ Finset.univ.filter (i < ·), parts i j

/-- Suppose a matrix of multisets has identical row and column supports. If a
nonempty portion sent from any row to later columns fails to be a submultiset
of those columns' total support, all off-diagonal entries are empty. -/
theorem jacquetSupportChunks_eq_diagonal (S : Fin k → Multiset α) (parts : Fin k → Fin k → Multiset α)
    (hrow : ∀ i, ∑ j, parts i j = S i)
    (hcol : ∀ j, ∑ i, parts i j = S j)
    (htail : ∀ i, jacquetSupportTail parts i ≠ 0 →
      ¬ jacquetSupportTail parts i ≤ ∑ j ∈ Finset.univ.filter (i < ·), S j) :
    ∀ i j, parts i j = if i = j then S i else 0 := by
  have hright (i : Fin k) : jacquetSupportTail parts i = 0 := by
    by_contra hn
    exact htail i hn (Finset.sum_le_sum (fun j _ => by
      rw [← hcol j]
      exact Finset.single_le_sum (fun x _ => Multiset.zero_le (parts x j)) (Finset.mem_univ i)))
  have habove (i j : Fin k) (hij : i < j) : parts i j = 0 := by
    have h : parts i j ≤ jacquetSupportTail parts i :=
      Finset.single_le_sum (fun x _ => Multiset.zero_le (parts i x)) (by simp [hij])
    rw [hright i] at h
    exact le_antisymm h (Multiset.zero_le _)
  have hbelow (j : Fin k) : ∀ i, j < i → parts i j = 0 := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      have hr : ∑ i, parts j i = parts j j := by
        apply Finset.sum_eq_single j
        · intro i _ hne
          exact (lt_or_gt_of_ne hne).elim (fun h => ih i h j h) (habove j i)
        · simp
      have hc : (∑ i ∈ Finset.univ.erase j, parts i j) + parts j j = 0 + parts j j := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ j), hcol j, ← hrow j, hr, zero_add]
      have hz := add_right_cancel hc
      intro i hij
      have h : parts i j ≤ ∑ b ∈ Finset.univ.erase j, parts b j :=
        Finset.single_le_sum (fun x _ => Multiset.zero_le (parts x j)) (by simp [ne_of_gt hij])
      rw [hz] at h
      exact le_antisymm h (Multiset.zero_le _)
  intro i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, ← hrow i]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hne
      exact (lt_or_gt_of_ne hne).elim (hbelow j i) (habove i j)
    · simp
  · rw [if_neg hij]
    exact (lt_or_gt_of_ne hij).elim (habove i j) (hbelow j i)

/-- The tail obstruction holds when each nonempty outgoing tail contains a
specified last member absent from every later column's support. -/
theorem jacquetSupportChunks_eq_diagonal_of_terminal (S : Fin k → Multiset α)
    (parts : Fin k → Fin k → Multiset α) (terminal : Fin k → α)
    (hrow : ∀ i, ∑ j, parts i j = S i)
    (hcol : ∀ j, ∑ i, parts i j = S j)
    (htail : ∀ i, jacquetSupportTail parts i ≠ 0 →
      terminal i ∈ jacquetSupportTail parts i)
    (habsent : ∀ i j, i < j → terminal i ∉ S j) :
    ∀ i j, parts i j = if i = j then S i else 0 := by
  apply jacquetSupportChunks_eq_diagonal S parts hrow hcol
  intro i hn hle
  obtain ⟨j, hj, hjmem⟩ := Multiset.mem_sum.mp (Multiset.mem_of_le hle (htail i hn))
  exact habsent i j (Finset.mem_filter.mp hj).2 hjmem

end Langlands.KazhdanPatterson
