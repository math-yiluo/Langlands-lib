import Langlands.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Geometric.BlockWeylCutProof

/-! # Indexing coordinate cuts by consecutive blocks -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear.BlockShape

open Geometric
open scoped BigOperators

variable {n : ℕ} (B : BlockShape n)

/-- The block immediately to the left of the indexed cut. -/
def cutLeftBlock (j : Fin (B.length - 1)) : Fin B.length :=
  ⟨j.val, by have := j.isLt; omega⟩

/-- The block immediately to the right of the indexed cut. -/
def cutRightBlock (j : Fin (B.length - 1)) : Fin B.length :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

private def leftCoordinate (j : Fin (B.length - 1)) : Fin n :=
  B.index (B.cutLeftBlock j) ⟨B.size (B.cutLeftBlock j) - 1, by have := B.positive (B.cutLeftBlock j); omega⟩

private def rightCoordinate (j : Fin (B.length - 1)) : Fin n :=
  B.index (B.cutRightBlock j) ⟨0, B.positive _⟩

private theorem rightCoordinate_val (j : Fin (B.length - 1)) :
    (B.rightCoordinate j).val = (B.leftCoordinate j).val + 1 := by
  simp only [rightCoordinate, leftCoordinate, index, Function.Embedding.coeFn_mk,
    indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have hj : j.val + 1 ≤ B.length := by have := j.isLt; omega
  have hj' : j.val ≤ B.length := by omega
  change (∑ i : Fin (j.val + 1), B.size (Fin.castLE hj i)) + 0 =
    (∑ i : Fin j.val, B.size (Fin.castLE hj' i)) + (B.size (B.cutLeftBlock j) - 1) + 1
  rw [Fin.sum_univ_castSucc]
  have hl : Fin.castLE hj (Fin.last j.val) = B.cutLeftBlock j := Fin.ext rfl
  have hs : (∑ i : Fin j.val, B.size (Fin.castLE hj i.castSucc)) =
      ∑ i : Fin j.val, B.size (Fin.castLE hj' i) :=
    Finset.sum_congr rfl fun _ _ => congrArg B.size (Fin.ext rfl)
  rw [hl, hs, add_zero]
  have h := B.positive (B.cutLeftBlock j)
  omega

/-- The coordinate label of a cut is the last coordinate of the left block. -/
def cutCoordinate (j : Fin (B.length - 1)) : Fin (n - 1) :=
  ⟨(B.leftCoordinate j).val, by
    have h := B.rightCoordinate_val j
    have hlt := (B.rightCoordinate j).isLt
    omega⟩

theorem cutCoordinate_strictMono : StrictMono B.cutCoordinate := by
  intro j k hjk
  have h := (B.index_lt_iff
    ⟨B.size (B.cutLeftBlock j) - 1, by have := B.positive (B.cutLeftBlock j); omega⟩
    ⟨B.size (B.cutLeftBlock k) - 1, by have := B.positive (B.cutLeftBlock k); omega⟩).mpr
      (Or.inl (show B.cutLeftBlock j < B.cutLeftBlock k from hjk))
  exact h

private theorem cutCoordinate_mem_iff (C : BlockShape n) (j : Fin (B.length - 1)) :
    B.cutCoordinate j ∈ C.cuts ↔
      blockIndex C (B.leftCoordinate j) ≠ blockIndex C (B.rightCoordinate j) := by
  have hr := B.rightCoordinate_val j
  constructor
  · intro hm he
    have h := (blockIndex_eq_iff_cut_sides C _ _).mp he (B.cutCoordinate j) hm
    change (B.leftCoordinate j).val ≤ (B.leftCoordinate j).val ↔
      (B.rightCoordinate j).val ≤ (B.leftCoordinate j).val at h
    omega
  · intro hne
    by_contra hm
    apply hne
    apply (blockIndex_eq_iff_cut_sides C _ _).mpr
    intro i hi
    have hne' : i.val ≠ (B.leftCoordinate j).val := by
      intro he
      have hi' : i = B.cutCoordinate j := Fin.ext he
      exact hm (hi' ▸ hi)
    omega

theorem cutCoordinate_mem (j : Fin (B.length - 1)) : B.cutCoordinate j ∈ B.cuts := by
  apply (B.cutCoordinate_mem_iff B j).mpr
  rw [leftCoordinate, rightCoordinate, blockIndex_index, blockIndex_index]
  intro h
  have hv := congrArg Fin.val h
  change j.val = j.val + 1 at hv
  omega

/-- The adjacent block pairs enumerate all interior coordinate cuts in order. -/
def cutBlockEquiv : Fin (B.length - 1) ≃ ↥B.cuts :=
  Equiv.ofBijective (fun j => ⟨B.cutCoordinate j, B.cutCoordinate_mem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => B.cutCoordinate_strictMono.injective (congrArg Subtype.val h),
        by simp [B.cuts_card]⟩)

@[simp]
theorem cutBlockEquiv_val (j : Fin (B.length - 1)) :
    (B.cutBlockEquiv j).val = B.cutCoordinate j := rfl

/-- A prefix of blocks and its corresponding coordinate interval agree. -/
theorem blockIndex_le_cutLeftBlock_iff (a : Fin n) (j : Fin (B.length - 1)) :
    blockIndex B a ≤ B.cutLeftBlock j ↔ a.val ≤ (B.cutCoordinate j).val := by
  obtain ⟨⟨i, b⟩, rfl⟩ := B.indexEquiv.surjective a
  change blockIndex B (B.index i b) ≤ B.cutLeftBlock j ↔
    B.index i b ≤ B.leftCoordinate j
  rw [blockIndex_index, leftCoordinate]
  simp only [← not_lt, B.index_lt_iff]
  refine not_congr ⟨Or.inl, ?_⟩
  rintro (h | ⟨h, hb⟩)
  · exact h
  · subst i
    have hi := b.isLt
    exact False.elim (by omega)

/-- A fine cut is retained exactly when it separates two outer blocks. -/
theorem flatten_cutCoordinate_mem_iff (S : BlockRefinement B)
    (j : Fin ((B.flatten S).length - 1)) :
    (B.flatten S).cutCoordinate j ∈ B.cuts ↔
      ((B.flattenBlockEquiv S).symm ((B.flatten S).cutLeftBlock j)).1 ≠
        ((B.flattenBlockEquiv S).symm ((B.flatten S).cutRightBlock j)).1 := by
  rw [cutCoordinate_mem_iff, leftCoordinate, rightCoordinate,
    B.flatten_index, B.flatten_index, blockIndex_index, blockIndex_index]

end Langlands.GeneralLinear.BlockShape
