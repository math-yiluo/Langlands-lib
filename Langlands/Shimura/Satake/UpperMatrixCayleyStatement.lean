import Langlands.Shimura.Satake.UpperMatrixFiltration
import Mathlib.Algebra.Algebra.Pi

/-! # The finite Cayley series on strictly upper triangular matrices -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {P : Type*} {F : P → Type*} {n : ℕ}
  [∀ w, Ring (F w)] [∀ w, Algebra ℚ (F w)]

/-- The polynomial `X ∑ₖ (r • X)ᵏ`, with the sum through degree `n`. -/
def upperCayleySeries (r : ℚ) (X : MatrixFamily F n) : MatrixFamily F n :=
  X * upperGeometricSum (r • X)

/-- The finite Cayley series preserves strict upper triangularity, is inverted
by switching the sign of the parameter, and acts as the identity on the
leading depth of a difference. -/
def UpperMatrixCayleyStatement (F : P → Type*) [∀ w, Ring (F w)]
    [∀ w, Algebra ℚ (F w)] (n : ℕ) : Prop :=
  (∀ (r : ℚ) (X : MatrixFamily F n), MatrixDepth 1 X →
    MatrixDepth 1 (upperCayleySeries r X) ∧
      upperCayleySeries r X * (1 - r • X) = X ∧
      upperCayleySeries (-r) (upperCayleySeries r X) = X) ∧
  ∀ (r : ℚ) (d : ℕ) (X Y : MatrixFamily F n), MatrixDepth 1 X → MatrixDepth 1 Y →
    MatrixDepth (F := F) (n := n) d (X - Y) →
      MatrixDepth (F := F) (n := n) (d + 1)
        (upperCayleySeries r X - upperCayleySeries r Y - (X - Y))

end Langlands.Shimura.KottwitzUnramified.Satake
