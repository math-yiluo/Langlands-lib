import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Self-duality of a lattice representation away from the group order -/

set_option autoImplicit false

universe u v w

open scoped TensorProduct

namespace Langlands.Representation

/-- A finite group acting on a finite free integral lattice has a self-dual
representation after scalar extension to any field in which its order is a unit. -/
def LatticeSelfDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : Type v) [Group G] [Finite G]
    (_hG : (Nat.card G : k) ≠ 0) (X : Type w) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : G →* (X ≃ₗ[ℤ] X)),
    ∃ b : (k ⊗[ℤ] X) ≃ₗ[k] Module.Dual k (k ⊗[ℤ] X),
      ∀ (g : G) (x y : k ⊗[ℤ] X),
        b ((ρ g).toLinearMap.baseChange k x) ((ρ g).toLinearMap.baseChange k y) = b x y

end Langlands.Representation
