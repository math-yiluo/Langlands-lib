import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Invariant.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Flatness over invariants from degree-lowering divided differences -/

set_option autoImplicit false

universe u v w

namespace Langlands.CommutativeAlgebra

/-- A finite group of invertible order acts on a domain `S` with invariant ring `A`.
If for each generator the differences admit a common nonzero divisor with strictly
lower degree quotients whenever nonzero, then `S` is flat over `A`. -/
def DividedDifferenceFlatStatement : Prop :=
  ∀ (A : Type u) (S : Type v) (G : Type w) [CommRing A] [CommRing S] [IsDomain S]
    [Algebra A S] [FaithfulSMul A S] [Group G] [Finite G] [MulSemiringAction G S]
    [SMulCommClass G A S] [Algebra.IsInvariant A S G],
    IsUnit (Nat.card G : S) → ∀ (D : Set G), Subgroup.closure D = ⊤ →
    ∀ (degree : S → ℕ),
      (∀ g ∈ D, ∃ a : S, a ≠ 0 ∧ ∀ x : S,
        ∃ y : S, x - g • x = a * y ∧ (y = 0 ∨ degree y < degree x)) → Module.Flat A S

end Langlands.CommutativeAlgebra
