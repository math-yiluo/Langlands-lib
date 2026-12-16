import Langlands.LinearAlgebra.CyclicMatrixTranspose
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Regular square matrices are the cyclic ones -/

universe u

namespace Langlands

/-- Over a field, the centralizer of a square matrix of size `n` has dimension `n` exactly when
the matrix has a cyclic vector. -/
def RegularMatrixCyclicStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (A : Matrix (Fin n) (Fin n) k),
    Module.finrank k (Subalgebra.centralizer k ({A} : Set (Matrix (Fin n) (Fin n) k))) = n ↔
      HasCyclicMatrixVector A

end Langlands
