import Langlands.Ngo.Local.CoinvariantDual

/-! # Components of an inertia-fixed split torus -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative Representation

universe u v

/-- The point of the diagonalizable group `Spec K[M]` given by evaluation at `χ`. -/
def diagonalPoint {K M : Type u} [Field K] [AddCommGroup M] (χ : Multiplicative M →* Kˣ) :
    PrimeSpectrum (AddMonoidAlgebra K M) :=
  ⟨RingHom.ker (AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp χ)).toRingHom,
    RingHom.ker_isPrime _⟩

/-- A fixed point viewed in the spectrum of the group algebra of character coinvariants. -/
def fixedTorusSpecPoint {K X : Type u} [Field K] [AddCommGroup X] {I : Type v} [Group I]
    (ρ : Representation ℤ I X) (χ : fixedDualPoints ρ K) :
    PrimeSpectrum (AddMonoidAlgebra K ρ.Coinvariants) :=
  diagonalPoint ((coinvariantDualEquiv ρ K).symm χ)

/-- The neutral component on field-valued points is the annihilator of the torsion
characters. For an invariant point this tests exactly the characters some positive
multiple of which belongs to the subgroup of inertia differences. -/
def FixedTorusComponentsStatement : Prop :=
  ∀ {K : Type u} [Field K],
    (∀ {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] (χ : Multiplicative M →* Kˣ),
      diagonalPoint χ ∈ connectedComponent (diagonalPoint (1 : Multiplicative M →* Kˣ)) ↔
        ∀ m, IsOfFinAddOrder m → χ (ofAdd m) = 1) ∧
    (∀ {I : Type v} [Group I] {X : Type u} [AddCommGroup X] [Module.Finite ℤ X]
        (ρ : Representation ℤ I X) (χ : fixedDualPoints ρ K),
      fixedTorusSpecPoint ρ χ ∈ connectedComponent (fixedTorusSpecPoint ρ (1 : fixedDualPoints ρ K)) ↔
        ∀ x, (∃ n : ℕ, 0 < n ∧ n • x ∈ Coinvariants.ker ρ) → χ.val (ofAdd x) = 1)

end Langlands.Ngo.Local
