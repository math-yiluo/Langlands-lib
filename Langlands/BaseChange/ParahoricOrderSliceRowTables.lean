import Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization
import Langlands.BaseChange.InducedRotationCosetTrace
import Langlands.BaseChange.ParahoricOrderSliceLeviBlocks

/-! # The binary tables for the cyclic row induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open CyclicPrincipalSeriesRowFactorization GeneralLinear Geometric InducedRotationCosetTrace
  MinimalRepresentativeTables

theorem parahoricOrderSliceBlockShape_eq_singletons_iff {m : ℕ} (B C : BlockShape (m + 1))
    (w : MinimalRepresentatives B C) (i : Fin B.length) :
    parahoricOrderSliceBlockShape B C w i = BlockShape.singletons (B.size i) ↔
      ∀ j, (tablesEquiv B C w).1 j i ≤ 1 := by
  change ChainCosetCompression.levelShape
    (fun a => DiagonalChainCoset.compositionJumps C (w.val (B.index i a))) =
      BlockShape.singletons (B.size i) ↔ ∀ j, blockTable B C w.val j i ≤ 1
  rw [restrictedJumps_eq_stepJumps w.2 i]
  exact genShape_eq_singletons_iff _ (sum_blockTable_col B C w.val i)

open Classical in
/-- With column sizes divisible by `r`, exactly one minimal representative in the
cyclic row induction has singleton restricted shapes if every column has size `r`. -/
def ParahoricOrderSliceRowTableCountStatement : Prop :=
  ∀ {m r d : ℕ} (h : m + 1 = r * (d + 1)) (C : BlockShape (m + 1)),
    (∀ j, r ∣ C.size j) →
    (Finset.univ.filter (fun w : MinimalRepresentatives (rowShape h) C =>
      ∀ i, parahoricOrderSliceBlockShape (rowShape h) C w i =
        BlockShape.singletons ((rowShape h).size i))).card =
      if ∀ j, C.size j = r then 1 else 0

theorem parahoricOrderSliceRowTableCount : ParahoricOrderSliceRowTableCountStatement := by
  classical
  intro m r d h C hdiv
  let B := rowShape h
  let ε := tablesEquiv B C
  let S := Finset.univ.filter (fun w : MinimalRepresentatives B C =>
    ∀ i, parahoricOrderSliceBlockShape B C w i = BlockShape.singletons (B.size i))
  change S.card = _
  have hB (i : Fin B.length) : B.size i = d + 1 := rfl
  have hbin (w : MinimalRepresentatives B C) : w ∈ S ↔ ∀ j i, (ε w).1 j i ≤ 1 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      parahoricOrderSliceBlockShape_eq_singletons_iff]
    exact forall_comm
  have hcols (w : MinimalRepresentatives B C) (hw : w ∈ S) (j : Fin C.length) :
      C.size j = r ∧ ∀ i, (ε w).1 j i = 1 := by
    have hsum : ∑ i, (ε w).1 j i = C.size j := (ε w).2.1 j
    have hone : ∑ _i : Fin B.length, (1 : ℕ) = r := by simp [show B.length = r from rfl]
    have hle : C.size j ≤ r := by
      rw [← hsum, ← hone]
      exact Finset.sum_le_sum (fun i _ => (hbin w).mp hw j i)
    have hj : C.size j = r := le_antisymm hle (Nat.le_of_dvd (C.positive j) (hdiv j))
    exact ⟨hj, fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => (hbin w).mp hw j i)).mp
      (hsum.trans (hj.trans hone.symm)) i (Finset.mem_univ i)⟩
  by_cases hc : ∀ j, C.size j = r
  · have hlen : C.length = d + 1 := by
      have hsum := C.sum_eq
      simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have hr : r ≠ 0 := by intro hr; simp [hr] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr)
        (hsum.trans (h.trans (Nat.mul_comm _ _)))
    let a : Tables C B := ⟨fun _ _ => 1,
      fun j => by simp [hc j, show B.length = r from rfl],
      fun i => by simp [hB i, hlen]⟩
    rw [ite_eq_left hc, Finset.card_eq_one]
    refine ⟨ε.symm a, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · apply (hbin _).mpr
      rw [ε.apply_symm_apply]
      exact fun _ _ => le_rfl
    · intro w hw
      apply ε.injective
      rw [ε.apply_symm_apply]
      exact Subtype.ext (funext fun j => funext fun i => (hcols w hw j).2 i)
  · rw [ite_eq_right hc, Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hc fun j => (hcols w hw j).1

end Langlands.BaseChange
