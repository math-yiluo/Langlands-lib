import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! # Pair counts for finite constituent multisets -/

noncomputable section

open scoped BigOperators

namespace Langlands.Automorphic.Unramified

variable {α : Type*} [DecidableEq α]

/-- Number of equal pairs with one entry from each multiset, counted with multiplicity. -/
def countLocalConstituentPairs (A B : Multiset α) : ℤ :=
  (A.map fun a => (B.count a : ℤ)).sum

private theorem countLocalConstituentPairs_eq_sum_counts
    (A B : Multiset α) (S : Finset α) (hA : A.toFinset ⊆ S) :
    countLocalConstituentPairs A B = ∑ x ∈ S, (A.count x : ℤ) * (B.count x : ℤ) := by
  calc
    countLocalConstituentPairs A B =
        ∑ x ∈ A.toFinset, (A.count x : ℤ) * (B.count x : ℤ) := by
      rw [countLocalConstituentPairs, Finset.sum_multiset_map_count]
      simp
    _ = _ := Finset.sum_subset hA fun x _ hx => by
      have h := Multiset.count_eq_zero_of_notMem (fun hm => hx (Multiset.mem_toFinset.mpr hm))
      simp [h]

/-- The two self counts and the mixed count determine whether the multisets agree. -/
theorem eq_of_countLocalConstituentPairs (A B : Multiset α)
    (hAA : countLocalConstituentPairs A A = countLocalConstituentPairs A B)
    (hBB : countLocalConstituentPairs B B = countLocalConstituentPairs A B) : A = B := by
  let S := A.toFinset ∪ B.toFinset
  have hA : A.toFinset ⊆ S := Finset.subset_union_left
  have hB : B.toFinset ⊆ S := Finset.subset_union_right
  have hzero : (∑ x ∈ S, ((A.count x : ℤ) - (B.count x : ℤ)) ^ 2) = 0 := by
    calc
      (∑ x ∈ S, ((A.count x : ℤ) - (B.count x : ℤ)) ^ 2) =
          ∑ x ∈ S, ((A.count x : ℤ) * (A.count x : ℤ) +
            (B.count x : ℤ) * (B.count x : ℤ) -
            2 * ((A.count x : ℤ) * (B.count x : ℤ))) := by
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = countLocalConstituentPairs A A + countLocalConstituentPairs B B -
          2 * countLocalConstituentPairs A B := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← countLocalConstituentPairs_eq_sum_counts A A S hA,
          ← countLocalConstituentPairs_eq_sum_counts B B S hB,
          ← countLocalConstituentPairs_eq_sum_counts A B S hA]
      _ = 0 := by
        rw [hAA, hBB]
        ring
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ S
  · have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero x hx
    exact Int.ofNat_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  · have hxA : x ∉ A := fun h => hx (hA (Multiset.mem_toFinset.mpr h))
    have hxB : x ∉ B := fun h => hx (hB (Multiset.mem_toFinset.mpr h))
    simp [Multiset.count_eq_zero_of_notMem hxA, Multiset.count_eq_zero_of_notMem hxB]

/-- Computing the pair count from two finite enumerations preserves repetitions. -/
theorem countLocalConstituentPairs_of_families
    {I J : Type*} [Fintype I] [Fintype J] (a : I → α) (b : J → α) :
    countLocalConstituentPairs (Finset.univ.val.map a) (Finset.univ.val.map b) =
      ∑ i, ∑ j, if a i = b j then (1 : ℤ) else 0 := by
  classical
  simp only [countLocalConstituentPairs, Multiset.map_map]
  apply Finset.sum_congr rfl
  intro i _
  change ((Finset.univ.val.map b).count (a i) : ℤ) = _
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.sum_ite]
  simp

end Langlands.Automorphic.Unramified
