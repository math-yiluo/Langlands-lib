import Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization
import Langlands.BaseChange.MinimalRepresentativeTables

/-! # Central exponent separation for the equal-row Jacquet table -/

open scoped BigOperators

namespace Langlands.BaseChange

open GeneralLinear MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) (C : BlockShape (m + 1))

/-- The unique row-constant table when every target block size is divisible by `r`.
The coordinates of `Tables C (rowShape h)` list the target block first. -/
def cyclicJacquetBalancedTable (hdiv : ∀ j, r ∣ C.size j) : Tables C (rowShape h) := by
  have hr : 0 < r := by
    by_contra! hnr
    have hr' : r = 0 := by omega
    simp [hr'] at h
  refine ⟨fun j _ => C.size j / r, fun j => ?_, fun _ => ?_⟩
  · change (∑ _ : Fin r, C.size j / r) = C.size j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_comm]
    exact Nat.div_mul_cancel (hdiv j)
  · change (∑ j, C.size j / r) = d + 1
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [Finset.sum_mul]
    simp_rw [fun j => Nat.div_mul_cancel (hdiv j)]
    exact C.sum_eq.trans (h.trans (Nat.mul_comm _ _))

/-- The number of entries from row `i` assigned to the first `k` target blocks. -/
def cyclicJacquetPrefixSize (a : Tables C (rowShape h)) (k : ℕ) (i : Fin r) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin C.length => j.val < k), (a.1 j i : ℤ)

/-- The sum of twice the descending centered segment powers in the first `k`
target blocks. A prefix of length `x` of a centered row of length `d+1`
contributes `x * (d+1-x)`. -/
def cyclicJacquetPrefixExponent (a : Tables C (rowShape h)) (k : ℕ) : ℤ :=
  ∑ i : Fin r, cyclicJacquetPrefixSize h C a k i *
    (((d + 1 : ℕ) : ℤ) - cyclicJacquetPrefixSize h C a k i)

private theorem sum_cyclicJacquetPrefixSize (a : Tables C (rowShape h)) (k : ℕ) :
    (∑ i : Fin r, cyclicJacquetPrefixSize h C a k i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin C.length => j.val < k), (C.size j : ℤ) := by
  unfold cyclicJacquetPrefixSize
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Nat.cast_sum _ _).symm.trans (congrArg Nat.cast (a.2.1 j))

private theorem cyclicJacquetPrefixSize_succ (a : Tables C (rowShape h))
    (j : Fin C.length) (i : Fin r) :
    cyclicJacquetPrefixSize h C a (j.val + 1) i =
      cyclicJacquetPrefixSize h C a j.val i + (a.1 j i : ℤ) := by
  classical
  unfold cyclicJacquetPrefixSize
  have hset : Finset.univ.filter (fun k : Fin C.length => k.val < j.val + 1) =
      insert j (Finset.univ.filter (fun k : Fin C.length => k.val < j.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Equality of all prefix exponents with the equal-row table forces equality
of the Jacquet tables. -/
def CyclicJacquetBalancedTableStatement : Prop :=
  ∀ (hdiv : ∀ j, r ∣ C.size j) (a : Tables C (rowShape h)),
    (∀ k, cyclicJacquetPrefixExponent h C a k =
      cyclicJacquetPrefixExponent h C (cyclicJacquetBalancedTable h C hdiv) k) →
    a = cyclicJacquetBalancedTable h C hdiv

theorem cyclicJacquetBalancedTable_unique : CyclicJacquetBalancedTableStatement h C := by
  intro hdiv a hexponents
  let b := cyclicJacquetBalancedTable h C hdiv
  have hp (k : ℕ) (i : Fin r) :
      cyclicJacquetPrefixSize h C a k i = cyclicJacquetPrefixSize h C b k i := by
    let x := cyclicJacquetPrefixSize h C a k
    let y : ℤ :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin C.length => j.val < k), (C.size j / r : ℕ)
    let s : ℤ := (d + 1 : ℕ)
    have hy (i : Fin r) : cyclicJacquetPrefixSize h C b k i = y := rfl
    have hs : (∑ i : Fin r, x i) = ∑ _ : Fin r, y := by
      rw [← Finset.sum_congr rfl (fun i _ => hy i)]
      exact (sum_cyclicJacquetPrefixSize h C a k).trans (sum_cyclicJacquetPrefixSize h C b k).symm
    have he : (∑ i : Fin r, x i * (s - x i)) = ∑ _ : Fin r, y * (s - y) := by
      have hk := hexponents k
      change cyclicJacquetPrefixExponent h C a k = cyclicJacquetPrefixExponent h C b k at hk
      simpa only [cyclicJacquetPrefixExponent, hy, s, x] using hk
    have hzero : (∑ i : Fin r, (x i - y) ^ 2) = 0 := by
      calc
        _ = (s - 2 * y) * (∑ i : Fin r, (x i - y)) -
            ((∑ i : Fin r, x i * (s - x i)) - ∑ _ : Fin r, y * (s - y)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hs, he, sub_self, sub_self, mul_zero, sub_zero]
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin r) _ =>
      sq_nonneg (x j - y)).mp hzero i (Finset.mem_univ i)
    have hmul : (x i - y) * (x i - y) = 0 := by simpa only [pow_two] using hsq
    have hxi : x i - y = 0 := (mul_eq_zero.mp hmul).elim id id
    exact (sub_eq_zero.mp hxi).trans (hy i).symm
  apply Subtype.ext
  funext j i
  have hs := (cyclicJacquetPrefixSize_succ h C a j i).symm.trans
    ((hp (j.val + 1) i).trans (cyclicJacquetPrefixSize_succ h C b j i))
  rw [hp j.val i] at hs
  exact Int.ofNat.inj (add_left_cancel hs)

end Langlands.BaseChange
