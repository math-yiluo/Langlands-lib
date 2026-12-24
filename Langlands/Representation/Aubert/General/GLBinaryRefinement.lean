import Langlands.Representation.Aubert.ActualCutComplex
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.GroupScheme.Rational.GeneralLinearStandardBlocksProof
import Langlands.Group.GL.RefinementCoordinates
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! # Independent cuts in the two blocks of a matrix Levi -/

noncomputable section
set_option maxHeartbeats 1000000
universe u

namespace Langlands.Aubert.General.RationalPointFamily.GL
open Langlands.GeneralLinear Geometric ActualCutComplex Shahidi
open GroupScheme.GeneralLinear (adjacentRootPair blockIndex_adjacent_eq_iff)

variable {a b : ℕ}

/-- Matrix edge of the first block in the ambient group. -/
def leftEdge (b : ℕ) (i : Fin (a-1)) : Fin (a+b-1) := ⟨i.val, by omega⟩

/-- Matrix edge of the second block in the ambient group. -/
def rightEdge (a : ℕ) (j : Fin (b-1)) : Fin (a+b-1) := ⟨a + j.val, by omega⟩

variable (ha : 0 < a) (hb : 0 < b)
local notation "C" => twoBlocks a b ha hb

/-- The refinement with the given cuts inside each of two blocks. -/
def binaryRefinement (s : Finset (Fin (a-1))) (t : Finset (Fin (b-1))) : BlockRefinement C :=
  Fin.cases (shape s) (Fin.cases (shape t) finZeroElim)

private theorem same_left (D : BlockShape (a+b)) (i : Fin (a-1)) :
    leftEdge b i ∈ D.uncuts ↔
      blockIndex D ((C).index 0 (adjacentRootPair i).val.1) =
        blockIndex D ((C).index 0 (adjacentRootPair i).val.2) := by
  rw [BlockShape.mem_uncuts_iff, ← blockIndex_adjacent_eq_iff,
    twoBlocks_index_first, twoBlocks_index_first]
  rfl

private theorem same_right (D : BlockShape (a+b)) (j : Fin (b-1)) :
    rightEdge a j ∈ D.uncuts ↔
      blockIndex D ((C).index 1 (adjacentRootPair j).val.1) =
        blockIndex D ((C).index 1 (adjacentRootPair j).val.2) := by
  rw [BlockShape.mem_uncuts_iff, ← blockIndex_adjacent_eq_iff,
    twoBlocks_index_second, twoBlocks_index_second]
  rfl

theorem leftEdge_uncut (i : Fin (a-1)) : leftEdge b i ∈ (C).uncuts := by
  exact (same_left ha hb C i).mpr ((blockIndex_index C 0 (adjacentRootPair i).val.1).trans
    (blockIndex_index C 0 (adjacentRootPair i).val.2).symm)

theorem rightEdge_uncut (j : Fin (b-1)) : rightEdge a j ∈ (C).uncuts := by
  exact (same_right ha hb C j).mpr ((blockIndex_index C 1 (adjacentRootPair j).val.1).trans
    (blockIndex_index C 1 (adjacentRootPair j).val.2).symm)

/-- Every uncut edge lies in precisely one of the two index ranges. -/
theorem edge_cases (e : Fin (a+b-1)) (h : e ∈ (C).uncuts) :
    (∃ i, leftEdge b i = e) ∨ (∃ j, rightEdge a j = e) := by
  by_cases h₁ : e.val < a-1
  · exact Or.inl ⟨⟨e.val, h₁⟩, Fin.ext rfl⟩
  by_cases h₂ : a ≤ e.val
  · exact Or.inr ⟨⟨e.val-a, by omega⟩, Fin.ext (show a + (e.val-a) = e.val by omega)⟩
  rw [BlockShape.mem_uncuts_iff, ← blockIndex_adjacent_eq_iff] at h
  have l : (adjacentRootPair e).val.1 = (C).index 0 ⟨a-1, by change a-1 < a; omega⟩ := by
    erw [twoBlocks_index_first]; apply Fin.ext; change e.val = a-1; omega
  have r : (adjacentRootPair e).val.2 = (C).index 1 ⟨0, hb⟩ := by
    erw [twoBlocks_index_second]; apply Fin.ext; change e.val + 1 = a + 0; omega
  erw [l, r, blockIndex_index, blockIndex_index] at h
  exact (zero_ne_one h).elim

variable (s : Finset (Fin (a-1))) (t : Finset (Fin (b-1)))
local notation "S" => binaryRefinement ha hb s t

theorem leftEdge_flatten (i : Fin (a-1)) : leftEdge b i ∈ ((C).flatten S).uncuts ↔ i ∉ s := by
  refine (same_left ha hb _ i).trans
    ((ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff C S 0
      (adjacentRootPair i).val.1 (adjacentRootPair i).val.2).trans ?_)
  change blockIndex (shape s) (adjacentRootPair i).val.1 =
    blockIndex (shape s) (adjacentRootPair i).val.2 ↔ _
  rw [blockIndex_adjacent_eq_iff, shape, BlockShape.cuts_cutEquiv_symm]

theorem rightEdge_flatten (j : Fin (b-1)) : rightEdge a j ∈ ((C).flatten S).uncuts ↔ j ∉ t := by
  refine (same_right ha hb _ j).trans
    ((ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff C S 1
      (adjacentRootPair j).val.1 (adjacentRootPair j).val.2).trans ?_)
  change blockIndex (shape t) (adjacentRootPair j).val.1 =
    blockIndex (shape t) (adjacentRootPair j).val.2 ↔ _
  rw [blockIndex_adjacent_eq_iff, shape, BlockShape.cuts_cutEquiv_symm]

variable (k : Type u) [CommRing k]

private theorem embedding_preimage_iff (H : Subgroup ((C).Levi k)) (m : (C).Levi k) :
    (C).leviEmbedding k m ∈ Parabolic.leviPreimage k C H ↔ m ∈ H := by
  rw [Parabolic.mem_leviPreimage_iff]
  constructor
  · rintro ⟨_, h⟩
    change (C).leviProjection k ((C).leviInParabolic k m) ∈ H at h
    rwa [BlockShape.leviProjection_section] at h
  · intro h
    exact ⟨((C).leviInParabolic k m).property, ((C).leviProjection_section k m).symm ▸ h⟩

/-- Restricting the flattened parabolic and radical to the block diagonal
amounts to imposing the two independent matrix conditions. -/
theorem binaryRefinement_mem (m : (C).Levi k) :
    ((C).leviEmbedding k m ∈ ((C).flatten S).parabolic k ↔
      m 0 ∈ (shape s).parabolic k ∧ m 1 ∈ (shape t).parabolic k) ∧
    ((C).leviEmbedding k m ∈ ((C).flatten S).unipotentSubgroup k ↔
      m 0 ∈ (shape s).unipotentSubgroup k ∧ m 1 ∈ (shape t).unipotentSubgroup k) := by
  have hP := ((C).flatten S).composedParabolic_eq_of_coordinates C S ((C).flattenBlockEquiv S)
    (fun x => ((C).flatten_size_flattenBlockEquiv S x).symm) k
    (fun i j x => (C).index_index_eq_flatten S ⟨i,j⟩ x)
  rw [← hP, ← Parabolic.flattenedUnipotentComparison k (a+b) C S,
    Parabolic.composedParabolic, Parabolic.composedUnipotent,
    embedding_preimage_iff, embedding_preimage_iff, mem_refinedParabolic, mem_refinedUnipotent]
  constructor <;> constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨h, h'⟩ i; fin_cases i
    · exact h
    · exact h'
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨h, h'⟩ i; fin_cases i
    · exact h
    · exact h'

end Langlands.Aubert.General.RationalPointFamily.GL
