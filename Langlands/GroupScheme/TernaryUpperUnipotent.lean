import Langlands.GroupScheme.SpecialLinearTernaryPresentation
import Langlands.GroupScheme.SpecialLinearTernaryLift

/-! # Upper unipotent ternary matrices in block coordinates -/

noncomputable section

universe u

open Matrix

namespace Langlands.GroupScheme.SpecialLinear.TernaryPresentation

open BinaryPresentation

variable {F : Type u} [Field F]

/-- The upper unipotent ternary matrix `[[1, x, z], [0, 1, y], [0, 0, 1]]`. -/
def upperTernary (x z y : F) : Matrix.SpecialLinearGroup (Fin 3) F :=
  ⟨!![1, x, z; 0, 1, y; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem coe_upperTernary (x z y : F) :
    ((upperTernary x z y : Matrix.SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      !![1, x, z; 0, 1, y; 0, 0, 1] := rfl

private theorem coe_upper' (t : F) :
    ((upper t : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, t; 0, 1] :=
  coe_upper t

/-- An upper unipotent ternary matrix factors through the two blocks and the corner. -/
theorem upperTernary_eq_mul (x z y : F) :
    upperTernary x z y = left (upper x) * upperTernary 0 (z - x * y) 0 * right (upper y) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_left, coe_right,
    coe_upperTernary, coe_upperTernary, leftMatrix, rightMatrix, coe_upper', coe_upper']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The corner matrix is the commutator of the two block unipotents. -/
theorem upperTernary_corner (t : F) :
    upperTernary 0 t 0 = right (upper 1) * left (upper (-t)) * (right (upper 1))⁻¹ *
      (left (upper (-t)))⁻¹ := by
  have h : upperTernary 0 t 0 * left (upper (-t)) * right (upper 1) =
      right (upper 1) * left (upper (-t)) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, coe_left, coe_right,
      coe_upperTernary, leftMatrix, rightMatrix, coe_upper', coe_upper']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  exact h

/-- The outer involution on upper unipotent matrices. -/
theorem outer_upperTernary (x z y : F) :
    outer (upperTernary x z y) = upperTernary y (x * y - z) x := by
  apply Subtype.ext
  rw [coe_outer, outerMatrix, Matrix.SpecialLinearGroup.coe_inv, coe_upperTernary,
    coe_upperTernary, Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antidiagonal, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply]

/-- Coefficient maps act entrywise. -/
theorem map_upperTernary {G : Type u} [Field G] (f : F →+* G) (x z y : F) :
    Matrix.SpecialLinearGroup.map f (upperTernary x z y) = upperTernary (f x) (f z) (f y) := by
  apply Subtype.ext
  change f.mapMatrix (!![1, x, z; 0, 1, y; 0, 0, 1] : Matrix (Fin 3) (Fin 3) F) =
    !![1, f x, f z; 0, 1, f y; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Langlands.GroupScheme.SpecialLinear.TernaryPresentation
