import Langlands.BaseChange.Norm
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Faithful actions on the fixed space of a cyclic operator -/

set_option autoImplicit false
open Langlands.BaseChange

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A commuting faithful algebra action descends without changing the
geometric dimension when the cyclic semilinear action has trivial norm. -/
def VirtualCyclicDescentStatement {L J V C : Type} [Field L] [CharZero L] [Field J]
    [Algebra L J] [AddCommGroup V] [Module J V] [Module L V] [IsScalarTower L J V]
    [FiniteDimensional J V] [Ring C] [Algebra L C] (σ : J ≃ₐ[L] J) (r : ℕ)
    (D : AddMonoid.End V) (F : C →ₐ[L] Module.End J V) : Prop :=
  IsCyclicAlgebra σ r → D ^ r = 1 → (∀ a x, D (a • x) = σ a • D x) →
  Function.Injective F → (∀ c x, D (F c x) = F c (D x)) →
  ∃ S : Submodule L V, (∀ x, x ∈ S ↔ D x = x) ∧ FiniteDimensional L S ∧
    Module.finrank L S = Module.finrank J V ∧
      ∃ G : C →ₐ[L] Module.End L S, Function.Injective G ∧ ∀ c x, (G c x).val = F c x.val

end Langlands.Shimura.PEL.KottwitzPointCount
