import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # The chamber sum in the compact Jacquet formula for general linear groups -/

namespace Langlands.BaseChange

/-- Sum of the first `k` entries of a sequence of block contributions. -/
def slopePartialSum {m : ℕ} (a : Fin m → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), a j

private theorem slopePartialSum_succ {m : ℕ} (a : Fin m → ℚ) (j : Fin m) :
    slopePartialSum a (j.val + 1) = slopePartialSum a j.val + a j := by
  have he : Finset.univ.filter (fun i : Fin m => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin m => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold slopePartialSum
  rw [he, Finset.sum_insert (by simp), add_comm]

/-- For centered slopes `x` with block weights `w`, each coarsening is a subset of the
interior cuts. The ordinary chamber test applies at each removed cut and the obtuse
chamber test applies at each retained cut. -/
def compactJacquetChamberSum {m : ℕ} (w x : Fin (m + 1) → ℚ) : ℤ :=
  ∑ cuts ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ cuts.card *
    (∏ i ∈ Finset.univ \ cuts, if x i.succ < x i.castSucc then (1 : ℤ) else 0) *
    ∏ i ∈ cuts, if 0 < slopePartialSum (fun j => w j * x j) (i.val + 1) then (1 : ℤ) else 0

private theorem exists_equal_chamber_tests {m : ℕ} (w x : Fin (m + 2) → ℚ)
    (hw : ∀ i, 0 < w i) (hcenter : ∑ i, w i * x i = 0) :
    ∃ i : Fin (m + 1), x i.succ < x i.castSucc ↔
      0 < slopePartialSum (fun j => w j * x j) (i.val + 1) := by
  let S := slopePartialSum (fun i => w i * x i)
  have hzero : S 0 = 0 := by simp [S, slopePartialSum]
  have hlast : S (m + 2) = 0 := by simpa [S, slopePartialSum, Fin.is_lt] using hcenter
  by_cases h : ∃ k < m + 2, 0 < S k
  · obtain ⟨kmax, hkmax, hmax⟩ :=
      Finset.exists_max_image (Finset.range (m + 3)) S (by simp)
    let M := (Finset.range (m + 3)).filter (fun k => S k = S kmax)
    have hM : M.Nonempty := ⟨kmax, Finset.mem_filter.mpr ⟨hkmax, rfl⟩⟩
    let k := M.min' hM
    obtain ⟨hkRange, hkMax⟩ := Finset.mem_filter.mp (Finset.min'_mem M hM)
    change k ∈ Finset.range (m + 3) at hkRange
    change S k = S kmax at hkMax
    obtain ⟨j, hj, hjpos⟩ := h
    have hpos : 0 < S k := by
      rw [hkMax]
      exact hjpos.trans_le (hmax j (Finset.mem_range.mpr (by omega)))
    have hk0 : 0 < k := by
      by_contra! hle
      rw [show k = 0 by omega, hzero] at hpos
      exact (lt_irrefl _ hpos)
    have hkn : k < m + 2 := by
      have hkr := Finset.mem_range.mp hkRange
      by_contra! hge
      rw [show k = m + 2 by omega, hlast] at hpos
      exact (lt_irrefl _ hpos)
    have hprev : S (k - 1) < S k := by
      have hp : k - 1 ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by omega)
      refine lt_of_le_of_ne ((hmax _ hp).trans_eq hkMax.symm) fun he => ?_
      have hpM : k - 1 ∈ M := Finset.mem_filter.mpr ⟨hp, he.trans hkMax⟩
      have hle : k ≤ k - 1 := Finset.min'_le M _ hpM
      omega
    have hnext : S (k + 1) ≤ S k :=
      (hmax _ (Finset.mem_range.mpr (by omega))).trans_eq hkMax.symm
    let i : Fin (m + 1) := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    have hleft := slopePartialSum_succ (fun j => w j * x j) i.castSucc
    have hright := slopePartialSum_succ (fun j => w j * x j) i.succ
    change S (i.val + 1) = S (k - 1) + w i.castSucc * x i.castSucc at hleft
    change S ((i.val + 1) + 1) = S (i.val + 1) + w i.succ * x i.succ at hright
    rw [hi] at hleft hright
    have hxL := pos_of_mul_pos_right
      (show 0 < w i.castSucc * x i.castSucc by linarith) (hw i.castSucc).le
    have hxR := nonpos_of_mul_nonpos_right
      (show w i.succ * x i.succ ≤ 0 by linarith) (hw i.succ)
    exact ⟨i, iff_of_true (hxR.trans_lt hxL) (by change 0 < S (i.val + 1); rwa [hi])⟩
  · by_contra hnone
    have hcut (i : Fin (m + 1)) : ¬ 0 < S (i.val + 1) :=
      fun hp => h ⟨i.val + 1, by omega, hp⟩
    have hlt (i : Fin (m + 1)) : x i.succ < x i.castSucc := by
      by_contra hi
      exact hnone ⟨i, iff_of_false hi (hcut i)⟩
    have hfirst : x 0 ≤ 0 := by
      have hstep := slopePartialSum_succ (fun j => w j * x j) 0
      change S 1 = S 0 + w 0 * x 0 at hstep
      rw [hzero, zero_add] at hstep
      have hnonpos : S 1 ≤ 0 := le_of_not_gt (hcut 0)
      exact nonpos_of_mul_nonpos_right (hstep ▸ hnonpos) (hw 0)
    have hx (j : Fin (m + 2)) : x j ≤ 0 := by
      induction j using Fin.induction with
      | zero => exact hfirst
      | succ i ih => exact (hlt i).le.trans ih
    have hneg : ∑ i, w i * x i < ∑ _ : Fin (m + 2), (0 : ℚ) :=
      Finset.sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (hx i))
        ⟨(0 : Fin (m + 1)).succ, Finset.mem_univ _,
          mul_neg_of_pos_of_neg (hw _) ((hlt 0).trans_le (hx _))⟩
    simp [hcenter] at hneg

/-- The alternating chamber sum is one for a single block and vanishes on every
proper block decomposition when the slopes have weighted mean zero. -/
theorem compactJacquetChamberSum_eq {m : ℕ} (w x : Fin (m + 1) → ℚ)
    (hw : ∀ i, 0 < w i) (hcenter : ∑ i, w i * x i = 0) :
    compactJacquetChamberSum w x = if m = 0 then 1 else 0 := by
  rw [compactJacquetChamberSum, ← Finset.prod_sub]
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨i, hi⟩ := exists_equal_chamber_tests w x hw hcenter
    simp only [Nat.succ_ne_zero, ite_false]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [hi, sub_self]

end Langlands.BaseChange
