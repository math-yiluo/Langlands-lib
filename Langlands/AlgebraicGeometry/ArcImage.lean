import Langlands.AlgebraicGeometry.JetLoci
import Langlands.Algebra.AffineJet.PolynomialLifting

/-! # Images of cylinders of constant Jacobian order -/

set_option autoImplicit false
noncomputable section

open Topology
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.AffineJet

/-- The finite exact fibres on the given cylinder yield finite unions of
planes on rational jets. -/
def CylinderFibresStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (S : Set (J → PowerSeries k))
    (N e : ℕ) (Z : Set (space k J N)), 2 * e < N → Admissible (N - e) S → Realizes S Z →
    (∀ x ∈ S, jacobianOrder f x = ↑e) →
    (∀ y, {x | x ∈ S ∧ evalArc f x = y}.Finite) →
    ∀ y : J × Fin N → k, UnionOfPlanes e
      {z | point (RingHom.id k) z ∈ Z ∧ evalJet N f z = y}

/-- The image is a cylinder at level `N`, and its constructible jet locus
has codimension increased by the order of the Jacobian. -/
def CylinderImageStatement : Prop :=
  ∀ (k J : Type*) [Field k] [IsAlgClosed k] [Fintype J] [DecidableEq J]
    (f : J → MvPolynomial J (PowerSeries k)) (S : Set (J → PowerSeries k))
    (N e : ℕ) (Z : Set (space k J N)), 2 * e < N → Admissible (N - e) S → Realizes S Z →
    IsIrreducible Z → (∀ x ∈ S, jacobianOrder f x = ↑e) →
    (∀ y, {x | x ∈ S ∧ evalArc f x = y}.Finite) →
    let T := evalArc f '' S
    let W := jetMorphism N f '' Z
    Admissible N T ∧ IsConstructible W ∧ IsIrreducible W ∧
      (∀ y, y ∈ T ↔ point (RingHom.id k) (truncate N y) ∈ W) ∧
      schemeCodim W = schemeCodim Z + (e : ℕ∞)

end Langlands.AffineJet
