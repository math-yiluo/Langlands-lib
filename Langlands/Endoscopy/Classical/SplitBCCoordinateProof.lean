import Langlands.Endoscopy.Classical.SplitBCStatement

/-! # Adjacent coordinates for split symplectic and odd special orthogonal groups -/

namespace Langlands.Endoscopy.SplitBC

universe u
variable {F : Type u} [Field F] {n : ℕ} (b : Family)

/-- The restriction of the GL coordinate reads the indicated matrix entry. -/
theorem coordinate_toAdd (i : Fin n) (a : unipotent b n F) :
    (coordinate b i a).toAdd = a.val.val (row b i) (nextCol b i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => cases b <;> rfl

/-- At the selected entries only the positive matrix unit of the root vector contributes. -/
theorem rootVector_adjacent (i j : Fin n) :
    rootVector b F j (row b i) (nextCol b i) = if i = j then 1 else 0 := by
  rw [rootVector, Matrix.sub_apply]
  have hmain : Matrix.single (row b j) (nextCol b j) (1 : F) (row b i) (nextCol b i) =
      if i = j then 1 else 0 := by
    simp [Matrix.single_apply, Fin.ext_iff, row, nextCol, eq_comm]
  rw [hmain, sub_eq_self]
  split
  · rfl
  · rename_i h
    apply Matrix.single_apply_of_row_ne
    cases b <;> simp [Fin.ext_iff, nextCol, row, Fin.val_rev, size] at h ⊢ <;> omega

/-- The short-root correction is beyond the selected columns. -/
theorem rootMatrix_adjacent (i j : Fin n) (x : F) :
    rootMatrix b j x (row b i) (nextCol b i) = if i = j then x else 0 := by
  have hne : row b i ≠ nextCol b i := by simp [Fin.ext_iff, row, nextCol]
  rw [rootMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
    zero_add, Matrix.smul_apply, rootVector_adjacent, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sub_eq_self]
  split
  · rename_i h
    apply Matrix.single_apply_of_col_ne
    rcases h with ⟨rfl, _⟩
    simp [Fin.ext_iff, row, nextCol, Fin.val_rev, size]
    omega
  · rfl

/-- Adjacent coordinates on the unipotent subgroup and on the pinned polynomials. -/
theorem coordinateStatement : CoordinateStatement.{u} := by
  intro F _ _ b n i
  refine ⟨coordinate_toAdd b i, ?_, rootMatrix_adjacent b i⟩
  intro a c
  rw [map_mul]
  rfl

end Langlands.Endoscopy.SplitBC
