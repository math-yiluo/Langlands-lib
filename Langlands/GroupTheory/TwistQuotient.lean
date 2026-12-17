import Langlands.GroupTheory.TwistCoinvariants

/-! # Torsion in coinvariants after a finite quotient -/

namespace Langlands.GroupTheory

universe u v w

/-- A finite kernel gives a surjection on torsion coinvariants, with kernel
represented by elements of the original kernel. This detects descent of characters. -/
def TwistQuotientStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (Q : Type v) [CommGroup Q] (π : P →* Q),
    Function.Surjective π → ∀ [Finite π.ker] (s : P ≃* P) (t : Q ≃* Q),
    (∀ p, π (s p) = t (π p)) →
    ∃ ρ : CommGroup.torsion (TwistCoinvariants s) →* CommGroup.torsion (TwistCoinvariants t),
      Function.Surjective ρ ∧
      (∀ a p, a.val = twistClass s p → (ρ a).val = twistClass t (π p)) ∧
      (∀ a, ρ a = 1 ↔ ∃ k : π.ker, a.val = twistClass s k.val) ∧
      ∀ (D : Type w) [CommGroup D] (κ : CommGroup.torsion (TwistCoinvariants s) →* D),
        (∃ χ : CommGroup.torsion (TwistCoinvariants t) →* D, χ.comp ρ = κ) ↔
        ∀ (k : π.ker) (a : CommGroup.torsion (TwistCoinvariants s)),
          a.val = twistClass s k.val → κ a = 1

end Langlands.GroupTheory
