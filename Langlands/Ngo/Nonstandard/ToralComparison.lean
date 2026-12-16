import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.Nonstandard.CharacterNaturality

/-! # Comparison of toral functions and Weyl invariants for paired groups -/

noncomputable section

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- Compatibility of a change of coordinates on the Cartan with integral characters
in the intersection of the two lattices. -/
def IdentifiesLinear {A B : BasedDatum} (ψ : Isogeny A B) {R : Type*} [CommRing R]
    (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X) : Prop :=
  ∀ (x : B.X) (y : A.X), ψ.pull (ratMap B.X x) = ratMap A.X y →
    t (toralLinear R x) = toralLinear R y

/-- The map on invariants restricts the map on the full polynomial rings. -/
def RestrictsToInvariants (A B : BasedDatum) {R : Type*} [CommRing R]
    (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum) : Prop :=
  ∀ f : toralInvariants R B.datum, (c f).val = t f.val

/-- The split affine comparison of Ngô Lemma 1.12.6. -/
def ToralComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B)
    (R : Type*) [CommRing R] : Prop :=
  IsUnit (firstIndex ψ : R) → IsUnit (secondIndex ψ : R) →
  (∃! t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X, IdentifiesLinear ψ t) ∧
  ∀ t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X, IdentifiesLinear ψ t →
    (∀ (u : A.X →ₗ[ℤ] A.X) (v : B.X →ₗ[ℤ] B.X), CompatibleSquare ψ ψ u v →
      ∀ f : toralAlgebra R B.X, toralMap R u (t f) = t (toralMap R v f)) ∧
    ∃! c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum,
      RestrictsToInvariants A B t c

/-- Equality of the two root products up to a scalar unit, before taking spectra. -/
def ToralDiscriminantStatement {A B : BasedDatum} (ψ : Isogeny A B)
    (R : Type*) [CommRing R] : Prop :=
  IsUnit (2 : R) → IsUnit (firstIndex ψ : R) → IsUnit (secondIndex ψ : R) →
  ∀ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t → RestrictsToInvariants A B t c →
      ∃ s : Rˣ, c (rootDiscriminant R B.datum) = (s : R) • rootDiscriminant R A.datum

end Langlands.Ngo.Nonstandard
