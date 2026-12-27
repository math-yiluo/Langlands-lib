import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Characteristic polynomials from finite power traces -/

namespace Langlands.Endoscopy.Generic

/-- Over a field of characteristic zero, two matrices of size `n` have the
same characteristic polynomial exactly when their first `n` power traces agree. -/
def PowerTracePolynomialStatement : Prop :=
  ∀ {E : Type} [Field E] [CharZero E] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) E),
    (∀ j : Fin n, Matrix.trace (X ^ (j.val + 1)) = Matrix.trace (Y ^ (j.val + 1))) ↔
      X.charpoly = Y.charpoly

end Langlands.Endoscopy.Generic
