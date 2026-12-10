import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Block

/-! # Matrix combinations of finite rows of module elements -/

open Matrix

namespace Langlands.AlgebraicGeometry.CoherentSheaves

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {m n o p : Type*}

/-- Multiply a row of module elements by a matrix on the right, using the
module action for each coefficient. -/
def moduleRowMul [Fintype m] (u : m → M) (A : Matrix m n R) : n → M :=
  fun j => ∑ i, A i j • u i

@[simp] theorem moduleRowMul_zero_left [Fintype m] (A : Matrix m n R) :
    moduleRowMul (0 : m → M) A = 0 := by
  ext j
  simp [moduleRowMul]

@[simp] theorem moduleRowMul_zero_right [Fintype m] (u : m → M) :
    moduleRowMul u (0 : Matrix m n R) = 0 := by
  ext j
  simp [moduleRowMul]

@[simp] theorem moduleRowMul_one [Fintype m] [DecidableEq m] (u : m → M) :
    moduleRowMul u (1 : Matrix m m R) = u := by
  ext j
  simp [moduleRowMul, Matrix.one_apply]

@[simp] theorem moduleRowMul_neg [Fintype m] (u : m → M) (A : Matrix m n R) :
    moduleRowMul u (-A) = -moduleRowMul u A := by
  ext j
  simp [moduleRowMul]

theorem moduleRowMul_assoc [Fintype m] [Fintype n] (u : m → M)
    (A : Matrix m n R) (B : Matrix n o R) :
    moduleRowMul (moduleRowMul u A) B = moduleRowMul u (A * B) := by
  ext j
  simp only [moduleRowMul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem moduleRowMul_fromBlocks [Fintype m] [Fintype n] (u : m → M) (v : n → M)
    (A : Matrix m o R) (B : Matrix m p R) (C : Matrix n o R) (D : Matrix n p R) :
    moduleRowMul (Sum.elim u v) (fromBlocks A B C D) =
      Sum.elim (moduleRowMul u A + moduleRowMul v C) (moduleRowMul u B + moduleRowMul v D) := by
  ext j
  cases j <;> simp [moduleRowMul, Fintype.sum_sum_type]

/-- A unit matrix gives a new row from which the original row can be recovered
using the inverse matrix. -/
theorem moduleRowMul_inverse [Fintype m] [DecidableEq m] (u : m → M)
    {A : Matrix m m R} (hA : IsUnit A) :
    moduleRowMul (moduleRowMul u A) (Ring.inverse A) = u := by
  rw [moduleRowMul_assoc, Ring.mul_inverse_cancel _ hA, moduleRowMul_one]

/-- For two rows related by `uA = v` and `vB = u`, the product of the
opposite block unipotents sends the zero-padded first row to the
zero-padded second row. -/
theorem moduleRowMul_block_exchange [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {u : m → M} {v : n → M} {A : Matrix m n R} {B : Matrix n m R}
    (hA : moduleRowMul u A = v) (hB : moduleRowMul v B = u) :
    moduleRowMul (Sum.elim u (0 : n → M)) (fromBlocks 1 A 0 1 * fromBlocks 1 0 (-B) 1) =
      Sum.elim (0 : m → M) v := by
  rw [← moduleRowMul_assoc, moduleRowMul_fromBlocks, moduleRowMul_one,
    moduleRowMul_zero_left, add_zero, moduleRowMul_zero_left, add_zero, hA,
    moduleRowMul_fromBlocks, moduleRowMul_one, moduleRowMul_neg, hB, add_neg_cancel,
    moduleRowMul_zero_right, moduleRowMul_one, zero_add]

/-- Factoring the block transition makes the two transformed rows agree. -/
theorem moduleRowMul_block_glue [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {u : m → M} {v : n → M} {A : Matrix m n R} {B : Matrix n m R}
    {P Q : Matrix (m ⊕ n) (m ⊕ n) R}
    (hA : moduleRowMul u A = v) (hB : moduleRowMul v B = u)
    (hPQ : (fromBlocks 1 A 0 1 * fromBlocks 1 0 (-B) 1) * Q = P) :
    moduleRowMul (Sum.elim u (0 : n → M)) P = moduleRowMul (Sum.elim (0 : m → M) v) Q := by
  rw [← hPQ, ← moduleRowMul_assoc, moduleRowMul_block_exchange hA hB]

end Langlands.AlgebraicGeometry.CoherentSheaves
