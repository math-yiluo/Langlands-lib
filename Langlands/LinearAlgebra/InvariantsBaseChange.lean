import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Invariants under arbitrary extension of scalars when the group order is a unit -/

set_option autoImplicit false
open scoped TensorProduct

universe u v w x y

namespace Langlands.LinearAlgebra

/-- If `e` realizes a scalar extension of representations of a finite group of
invertible order, it also realizes scalar extension on the invariant modules. -/
def InvariantsBaseChangeStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (G : Type w) [Group G] [Finite G] (M : Type x) [AddCommGroup M] [Module R M]
    (N : Type y) [AddCommGroup N] [Module S N]
    (ρ : Representation R G M) (σ : Representation S G N) (e : S ⊗[R] M ≃ₗ[S] N),
    IsUnit (Nat.card G : R) →
    (∀ (g : G) (s : S) (m : M), σ g (e (s ⊗ₜ[R] m)) = e (s ⊗ₜ[R] ρ g m)) →
    ∃ f : S ⊗[R] ρ.invariants ≃ₗ[S] σ.invariants,
      ∀ (s : S) (m : ρ.invariants), (f (s ⊗ₜ[R] m)).val = e (s ⊗ₜ[R] m.val)

end Langlands.LinearAlgebra
