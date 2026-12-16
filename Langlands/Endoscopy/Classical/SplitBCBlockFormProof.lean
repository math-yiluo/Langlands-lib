import Langlands.Endoscopy.Classical.SplitBCStatement

/-! # Hyperbolic pairs in block order for the split B and C forms -/

namespace Langlands.Endoscopy.SplitBC

open scoped _root_.Matrix

variable {n : ℕ}

private lemma row_eq_iff (b : Family) (i j : Fin n) : row b i = row b j ↔ i = j := by
  simp [Fin.ext_iff, row]

private lemma rev_row_ge (b : Family) (i : Fin n) : n ≤ (row b i).rev.val := by
  cases b <;> simp only [Fin.val_rev, row, size] <;> omega

private lemma row_ne_rev (b : Family) (i j : Fin n) : row b i ≠ (row b j).rev :=
  ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le i.isLt (rev_row_ge b j)))

lemma blockIndex_injective (b : Family) (n : ℕ) : Function.Injective (blockIndex b n) := by
  rintro (i | i) (j | j) <;>
    simp [blockIndex, row_eq_iff, row_ne_rev, (row_ne_rev b j i).symm]

lemma blockIndex_sp_bijective (n : ℕ) : Function.Bijective (blockIndex .sp n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨blockIndex_injective _ _, ?_⟩
  simp [Index, size, two_mul]

variable (n) (F : Type*) [Field F]

theorem gram_sp_block :
    (gram .sp n F).submatrix (blockIndex .sp n) (blockIndex .sp n) = -Matrix.J (Fin n) F := by
  ext (i | i) (j | j) <;>
    simp [gram, blockIndex, Matrix.J, Matrix.one_apply, row_eq_iff, row_ne_rev,
      (row_ne_rev .sp i j).symm, -Fin.val_rev, rev_row_ge,
      Nat.not_le_of_lt (show (row .sp i).val < n from i.isLt), eq_comm]
  split <;> simp

theorem gram_oddSO_block :
    (gram .oddSO n F).submatrix (blockIndex .oddSO n) (blockIndex .oddSO n) =
      GroupScheme.OrthogonalMatrix.polarMatrix (Fin n) F := by
  ext (i | i) (j | j) <;>
    simp [gram, blockIndex, GroupScheme.OrthogonalMatrix.polarMatrix, Matrix.one_apply,
      row_eq_iff, row_ne_rev, (row_ne_rev .oddSO i j).symm, eq_comm]

/-- Block comparisons for both Gram matrices and the symplectic point criterion. -/
theorem blockForm : BlockFormStatement := by
  intro F _ _ n
  let s := blockIndex .sp n
  have hs := blockIndex_sp_bijective n
  refine ⟨hs, blockIndex_injective _ _, gram_sp_block n F, gram_oddSO_block n F, ?_⟩
  intro g
  rw [points, ite_eq_right (by decide : Family.sp ≠ .oddSO), inf_top_eq,
    SymplecticGroup.mem_iff']
  let A : Mat .sp n F := g.val
  change Aᵀ * gram .sp n F * A = gram .sp n F ↔ _
  rw [← (Matrix.submatrix_injective (α := F) hs.2 hs.2).eq_iff,
    Matrix.submatrix_mul _ _ s s s hs, Matrix.submatrix_mul _ _ s s s hs,
    gram_sp_block, Matrix.mul_neg, Matrix.neg_mul, neg_inj, ← Matrix.transpose_submatrix]
  rfl

end Langlands.Endoscopy.SplitBC
