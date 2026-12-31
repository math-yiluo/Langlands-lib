import Langlands.Endoscopy.CoTempered.MixedSourceOrientation
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-! # The two ordinary orientations from conjugate parabolics -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PrincipalCuts Aubert.General Aubert.Twisted
universe g r

namespace MixedSourceLevis
variable {L : LocalGroup.{g}}

/-- In the disconnected case one outside involution takes the parabolic,
Levi and unipotent radical to those of the other label. -/
def ConjugateCuts (P Q : Ordinary.{g,r} L) : Prop :=
  (∀ x : L.X, x ∈ L.identity) ∨
  ∃ δ : IndexTwo L.identity.toSubgroup,
    (∀ x, x ∈ P.P ↔ δ.conjugation x ∈ Q.P) ∧
    (∀ x, x ∈ P.M ↔ δ.conjugation x ∈ Q.M) ∧
    (∀ x, x ∈ P.U ↔ δ.conjugation x ∈ Q.U)

/-- Finite length preservation for the two normalized functors. -/
def PreservesLength (P : Ordinary.{g,r} L) : Prop :=
  letI := P.na
  SmoothRep.PreservesFiniteLength (jacquetFunctor.{g,r} P.h P.closed) ∧
  SmoothRep.PreservesFiniteLength (normalizedInductionFunctor.{g,r} P.h P.closed)

end MixedSourceLevis
open MixedSourceLevis

/-- Ordinary inputs to the averaged comparison, uniformly in the irreducible
representation of the full group. -/
def MixedSourceConjugationStatement : Prop :=
  ∀ {L : LocalGroup.{g}} (P Q : Ordinary.{g,r} L),
    ConjugateCuts P Q → PreservesLength P → ∀ π : L.Irr.{g,r},
      (induced P π).HasFiniteLength ∧ Oriented L (induced P π) (induced Q π)

#check MixedSourceConjugationStatement
end Langlands.Endoscopy.CoTempered
