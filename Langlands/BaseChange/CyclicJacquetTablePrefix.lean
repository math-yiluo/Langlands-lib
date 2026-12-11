import Langlands.BaseChange.CyclicJacquetBalancedTable
import Langlands.BaseChange.CyclicJacquetTableCentral

/-! # Prefix exponents of cyclic Steinberg Jacquet tables -/

open scoped BigOperators

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) {C : BlockShape (m + 1)}

private theorem prefixSize_succ (a : Tables C (rowShape h)) (i : Fin C.length) (j : Fin r) :
    cyclicJacquetPrefixSize h C a (i.val + 1) j =
      cyclicJacquetPrefixSize h C a i.val j + (a.1 i j : ℤ) := by
  have hset : Finset.univ.filter (fun l : Fin C.length => l.val < i.val + 1) =
      insert i (Finset.univ.filter (fun l : Fin C.length => l.val < i.val)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  unfold cyclicJacquetPrefixSize
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Twice the block exponent is the difference of the two consecutive twice-prefix
exponents. In particular the block exponents determine the prefix exponents. -/
theorem two_mul_tableBlockCentralExponent (a : Tables C (rowShape h)) (i : Fin C.length) :
    2 * tableBlockCentralExponent h a i =
      (cyclicJacquetPrefixExponent h C a (i.val + 1) : ℝ) -
        (cyclicJacquetPrefixExponent h C a i.val : ℝ) := by
  simp only [tableBlockCentralExponent, Finset.mul_sum, cyclicJacquetPrefixExponent,
    Int.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prefixSize_succ]
  have hprefix :
      ((∑ l with l < i, a.1 l j : ℕ) : ℝ) =
        (cyclicJacquetPrefixSize h C a i.val j : ℝ) := by
    unfold cyclicJacquetPrefixSize
    push_cast
    rfl
  unfold tableCellCentralExponent cyclicSteinbergCutExponent
  rw [hprefix]
  push_cast
  ring

/-- The block exponents of the equal-row table distinguish it from every other
table with the same margins. -/
def CyclicJacquetTablePrefixStatement : Prop :=
  ∀ (hdiv : ∀ i, r ∣ C.size i) (a : Tables C (rowShape h)),
    (∀ i, tableBlockCentralExponent h a i =
      tableBlockCentralExponent h (cyclicJacquetBalancedTable h C hdiv) i) →
    a = cyclicJacquetBalancedTable h C hdiv

theorem cyclicJacquetTablePrefix : CyclicJacquetTablePrefixStatement h (C := C) := by
  intro hdiv a hblocks
  let b := cyclicJacquetBalancedTable h C hdiv
  apply cyclicJacquetBalancedTable_unique h C hdiv a
  change ∀ k, cyclicJacquetPrefixExponent h C a k = cyclicJacquetPrefixExponent h C b k
  intro k
  induction k with
  | zero =>
      simp [cyclicJacquetPrefixExponent, cyclicJacquetPrefixSize]
  | succ k ih =>
      by_cases hk : k < C.length
      · let i : Fin C.length := ⟨k, hk⟩
        have he := congrArg (fun x : ℝ => 2 * x) (hblocks i)
        rw [two_mul_tableBlockCentralExponent, two_mul_tableBlockCentralExponent] at he
        change (cyclicJacquetPrefixExponent h C a (k + 1) : ℝ) -
            (cyclicJacquetPrefixExponent h C a k : ℝ) =
          (cyclicJacquetPrefixExponent h C b (k + 1) : ℝ) -
            (cyclicJacquetPrefixExponent h C b k : ℝ) at he
        rw [ih] at he
        exact_mod_cast sub_left_injective he
      · have hset : Finset.univ.filter (fun l : Fin C.length => l.val < k + 1) =
            Finset.univ.filter (fun l : Fin C.length => l.val < k) := by
          ext l
          have hl := l.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        simpa only [cyclicJacquetPrefixExponent, cyclicJacquetPrefixSize, hset] using ih

end Langlands.BaseChange.CyclicJacquetTableRefinement
