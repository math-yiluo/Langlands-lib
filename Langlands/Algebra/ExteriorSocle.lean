import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Detecting freeness by the image of the top exterior operator -/

universe u v w z

namespace Langlands.Algebra

/-- A finite exterior module is free if every vector killed by the positive
basis monomials lies in the image of the top basis monomial. -/
def ExteriorSocleStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F V)
    (M : Type w) [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
    [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M],
    (∀ x : M, (∀ s : Finset I, s.Nonempty → b.ExteriorAlgebra s • x = 0) →
      ∃ y : M, b.ExteriorAlgebra Finset.univ • y = x) →
    Module.Free (ExteriorAlgebra F V) M

end Langlands.Algebra
