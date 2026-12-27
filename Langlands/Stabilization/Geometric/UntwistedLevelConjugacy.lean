import Langlands.Stabilization.Descent.ParameterReduction
import Langlands.GroupScheme.Adjoint.InnerAction

/-! # Adjoint conjugacy of levels in the untwisted space -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization

open Descent.StableCorrespondence Descent.GeometricCoefficients

/-- A geometric conjugator with central Galois discrepancy gives a rational
adjoint conjugator on the same two sets of points when the twist is trivial. -/
def UntwistedLevelConjugacyStatement : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (B : Space k), B.twist = Iso.refl _ →
    ∀ {A : GroupScheme (Spec (CommRingCat.of k))} {p : B.group ⟶ A}
      (hp : IsAdjointQuotient p) (U U' : Set (rationalPoints B.group)),
      AdjointConjugate B U U' →
      ∃ m : rationalPoints A, hp.innerAction.act m '' U = U'

end Langlands.Stabilization
