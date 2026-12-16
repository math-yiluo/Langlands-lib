import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Freeness in one exceptional filtration degree -/

namespace Langlands.Algebra

universe u v w z

/-- If the total exterior module and all layers but one are free, the remaining
layer and each of its retracts are free as well. -/
def ExteriorFiltrationStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [Module.Finite F V],
    let A := ExteriorAlgebra F V
    ∀ (M : Type w) [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
      [Module.Finite F M] [Module.Free A M] (L : ℤ → Submodule A M) (l k u : ℤ),
      Monotone L → L l = ⊥ → L u = ⊤ → l ≤ k → k < u →
      let Q := fun j : ℤ => (L (j + 1)) ⧸ (L j).comap (L (j + 1)).subtype
      (∀ j, l ≤ j → j < u → j ≠ k → Module.Free A (Q j)) →
      Module.Free A (Q k) ∧
      ∀ (N : Type z) [AddCommGroup N] [Module A N] (s : N →ₗ[A] Q k) (p : Q k →ₗ[A] N),
        Function.LeftInverse p s → Module.Free A N

end Langlands.Algebra
