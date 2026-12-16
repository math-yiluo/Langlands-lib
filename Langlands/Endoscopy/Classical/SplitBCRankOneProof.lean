import Langlands.Endoscopy.Classical.SplitBCStatement

/-! # The final simple roots for Sp₂ and SO₃ -/

namespace Langlands.Endoscopy.SplitBC

/-- In rank one the short orthogonal root has both a reflected linear entry
and a quadratic entry, while the symplectic root has only one linear entry. -/
theorem rankOne : RankOneStatement := by
  intro F _ _ t x
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · ext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    simp [rootMatrix, rootVector, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.ext_iff, row, nextCol]
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    simp [rootMatrix, rootVector, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff, row, nextCol]
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> simp [size]

end Langlands.Endoscopy.SplitBC
