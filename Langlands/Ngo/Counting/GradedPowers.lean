import Langlands.Cohomology.Weights.PowerSums

/-! # Recovering graded characteristic polynomials from alternating power sums -/

noncomputable section
set_option autoImplicit false
open Polynomial Langlands.Cohomology.Weights
open scoped Classical

namespace Langlands.Ngo.Counting

/-- Across the two families, every root occurs in at most one degree. -/
def SeparatedRoots (P Q : ℤ → ℂ[X]) : Prop :=
  ∀ i j z, (z ∈ (P i).roots ∨ z ∈ (Q i).roots) →
    (z ∈ (P j).roots ∨ z ∈ (Q j).roots) → i = j

variable {P Q : ℤ → ℂ[X]}

theorem separatedRoots_of_weights {q : ℕ} (hq : 1 < q) {w : ℤ}
    (hP : ∀ i z, z ∈ (P i).roots → HasComplexWeight q (i + w) z)
    (hQ : ∀ i z, z ∈ (Q i).roots → HasComplexWeight q (i + w) z) : SeparatedRoots P Q := by
  intro i j z hi hj
  exact add_right_cancel ((hi.elim (hP i z) (hQ i z)).unique hq (hj.elim (hP j z) (hQ j z)))

private theorem prod_powerSum (s : Finset ℤ) (P : ℤ → ℂ[X]) (hm : ∀ i, (P i).Monic)
    (n : ℕ) : rootPowerSum (∏ i ∈ s, P i) n = ∑ i ∈ s, rootPowerSum (P i) n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, rootPowerSum_mul (hm i).ne_zero
      (monic_prod_of_monic s P fun j _ => hm j).ne_zero, ih]

private def chooseDegree (P Q : ℤ → ℂ[X]) (i : ℤ) := if Even i then P i else Q i

private theorem product_count (s : Finset ℤ) (hsep : SeparatedRoots P Q)
    (hm : ∀ i, (chooseDegree P Q i).Monic) (i : ℤ) (hi : i ∈ s) (z : ℂ)
    (hz : z ∈ (P i).roots ∨ z ∈ (Q i).roots) :
    (∏ j ∈ s, chooseDegree P Q j).roots.count z = (chooseDegree P Q i).roots.count z := by
  rw [count_roots_prod_of_monic s _ (fun j _ => hm j)]
  refine Finset.sum_eq_single_of_mem i hi fun j _ hji => Multiset.count_eq_zero.mpr fun hj => ?_
  apply hji
  refine hsep j i z ?_ hz
  unfold chooseDegree at hj
  split at hj
  · exact .inl hj
  · exact .inr hj

/-- Separated spectra allow recovery degree by degree. It suffices to know
all power sums beyond an arbitrary threshold. -/
theorem SeparatedRoots.eq_of_eventual (hsep : SeparatedRoots P Q) (s : Finset ℤ)
    (hP : ∀ i, (P i).Monic) (hQ : ∀ i, (Q i).Monic)
    (hP0 : ∀ i, (P i).eval 0 ≠ 0) (hQ0 : ∀ i, (Q i).eval 0 ≠ 0) {N : ℕ}
    (h : ∀ n ≥ N, ∑ i ∈ s, (i.negOnePow : ℤ) • rootPowerSum (P i) n =
      ∑ i ∈ s, (i.negOnePow : ℤ) • rootPowerSum (Q i) n) :
    ∀ i ∈ s, P i = Q i := by
  have hm : ∀ i, (chooseDegree P Q i).Monic := by
    intro i; unfold chooseDegree; split <;> [exact hP i; exact hQ i]
  have hm' : ∀ i, (chooseDegree Q P i).Monic := by
    intro i; unfold chooseDegree; split <;> [exact hQ i; exact hP i]
  have hp : ∏ i ∈ s, chooseDegree P Q i = ∏ i ∈ s, chooseDegree Q P i := by
    refine eq_of_monic_of_eventual_rootPowerSum_eq (monic_prod_of_monic _ _ fun i _ => hm i)
      (monic_prod_of_monic _ _ fun i _ => hm' i) ?_ ?_ (N := N) ?_
    · rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      unfold chooseDegree; split <;> [exact hP0 i; exact hQ0 i]
    · rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      unfold chooseDegree; split <;> [exact hQ0 i; exact hP0 i]
    · intro n hn
      rw [prod_powerSum s _ hm, prod_powerSum s _ hm', ← sub_eq_zero,
        ← sub_eq_zero.mpr (h n hn), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : Even i
      · simp [chooseDegree, he, (Int.negOnePow_eq_one_iff i).mpr he]
      · simp [chooseDegree, he, (Int.negOnePow_eq_neg_one_iff i).mpr
          (Int.not_even_iff_odd.mp he), sub_eq_add_neg, add_comm]
  intro i hi
  apply eq_of_monic_of_roots_eq (hP i) (hQ i)
  refine Multiset.ext' fun z => ?_
  by_cases hz : z ∈ (P i).roots ∨ z ∈ (Q i).roots
  · have hs : SeparatedRoots Q P := fun j k x hj hk => hsep j k x hj.symm hk.symm
    have hc := congrArg (fun f : ℂ[X] => f.roots.count z) hp
    rw [product_count s hsep hm i hi z hz, product_count s hs hm' i hi z hz.symm] at hc
    by_cases he : Even i
    · simpa only [chooseDegree, ite_eq_left he] using hc
    · simpa only [chooseDegree, ite_eq_right he] using hc.symm
  · rw [Multiset.count_eq_zero.mpr (not_or.mp hz).1, Multiset.count_eq_zero.mpr (not_or.mp hz).2]

end Langlands.Ngo.Counting
