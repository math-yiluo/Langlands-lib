import Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement

/-! # Finiteness of the root reflection group -/

set_option autoImplicit false

universe u v

namespace Langlands.Algebra.HarishChandra

/-- The root reflections generate a finite group when the abelian subalgebra
gives an adjoint weight decomposition of a reductive Lie algebra. -/
def RootReflectionGroupFiniteStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (L : Type v) [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [LieAlgebra.HasCentralRadical k L] (H : LieSubalgebra k L),
    IsLieAbelian H → (⨆ χ : H → k, LieModule.weightSpace L χ) = ⊤ →
      Finite (rootReflectionGroup H)

end Langlands.Algebra.HarishChandra
