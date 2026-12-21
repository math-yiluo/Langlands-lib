import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Mathlib.FieldTheory.Separable

/-! # A separable recurrence for the action of a twisted semisimple point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u

/-- A single separable recurrence over the ground field works for all the
matrices of the iterated adjoint action in the given representation. -/
def TwistRecurrenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) (s : rationalPoints G),
    IsConnectedReductive G → FiniteGeometricOuterOrder θ → TwistedSemisimple θ s →
    ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
      ∃ q : Polynomial F, q.Monic ∧ q.Separable ∧ q.eval 0 ≠ 0 ∧ q.eval 1 = 0 ∧
        ∀ g : rationalPoints G, ∑ i ∈ q.support, q.coeff i •
          (ρ.rationalMatrix ((rationalPoints.mapEquiv (adjointAt θ s))^[i] g)).val = 0

end Langlands.Endoscopy.Weighted.Unramified
