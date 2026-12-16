import Langlands.AlgebraicGeometry.AffineArc
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Linear conditions and polynomial images in finite jet spaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Topology
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat Classical

namespace Langlands.AffineJet

variable {J k K A B : Type*} [Field k] [Field K] {N : ℕ}

/-- The homogeneous linear polynomial associated to a linear form on jet coordinates. -/
def linearPolynomial [Fintype J] (a : (J × Fin N → k) →ₗ[k] k) :
    MvPolynomial (J × Fin N) k :=
  ∑ i, MvPolynomial.C (a (Pi.single i 1)) * MvPolynomial.X i

/-- The scheme locus cut out by equations `a` and nonvanishing conditions `b`. -/
def linearCut [Fintype J] (a : A → (J × Fin N → k) →ₗ[k] k)
    (b : B → (J × Fin N → k) →ₗ[k] k) : Set (space k J N) :=
  {p | let q : PrimeSpectrum (MvPolynomial (J × Fin N) k) := p
       (∀ i, linearPolynomial (a i) ∈ q.asIdeal) ∧
       (∀ j, linearPolynomial (b j) ∉ q.asIdeal)}

/-- A nonempty complement of finitely many linear sections in a linear space has
codimension equal to the rank of the equations. -/
def LinearCutStatement : Prop :=
  ∀ (k J A B : Type*) [Field k] [Fintype J] [Finite B] (N : ℕ)
    (a : A → (J × Fin N → k) →ₗ[k] k) (b : B → (J × Fin N → k) →ₗ[k] k),
    (∀ z : J × Fin N → k, point (RingHom.id k) z ∈ linearCut a b ↔
      (∀ i, a i z = 0) ∧ (∀ j, b j z ≠ 0)) ∧
    (∀ (K : Type*) [Field K] (φ : k →+* K) (z : J × Fin N → K),
      point φ z ∈ linearCut a b ↔
        (∀ i, ∑ l, φ (a i (Pi.single l 1)) * z l = 0) ∧
        (∀ j, ∑ l, φ (b j (Pi.single l 1)) * z l ≠ 0)) ∧
    IsLocallyClosed (linearCut a b) ∧
    ((linearCut a b).Nonempty → IsIrreducible (linearCut a b) ∧
      schemeCodim (linearCut a b) =
        ((Fintype.card J * N - finrank k
          (⨅ i, LinearMap.ker (a i) : Submodule k (J × Fin N → k))) : ℕ))

/-- The finite-level morphism attached to a polynomial self-map over the series ring. -/
def jetMorphism (N : ℕ) (f : J → MvPolynomial J (PowerSeries k)) :
    space k J N ⟶ space k J N :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (jetPolynomials N f)).toRingHom)

/-- Jet morphisms act by evaluation. Over an algebraically closed extension, membership
in the scheme image of a locally closed set can be tested by lifting a tuple. -/
def JetImagePointsStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Finite J] (N : ℕ) (f : J → MvPolynomial J (PowerSeries k))
    (K : Type*) [Field K] (φ : k →+* K),
    let F := evalJet N (fun i => MvPolynomial.map (PowerSeries.map φ) (f i))
    (∀ z : J × Fin N → K, jetMorphism N f (point φ z) = point φ (F z)) ∧
    ∀ [IsAlgClosed K] (Z : Set (space k J N)), IsLocallyClosed Z →
      ∀ y : J × Fin N → K, point φ y ∈ jetMorphism N f '' Z ↔
        ∃ z : J × Fin N → K, point φ z ∈ Z ∧ F z = y

/-- A finite union of translates of linear subspaces of dimension `e`. -/
def UnionOfPlanes (e : ℕ) (S : Set (J × Fin N → k)) : Prop :=
  ∃ T : Set ((J × Fin N → k) × Submodule k (J × Fin N → k)), T.Finite ∧
    (∀ p ∈ T, finrank k p.2 = e) ∧
    ∀ z, z ∈ S ↔ ∃ p ∈ T, z - p.1 ∈ p.2

/-- The image codimension increases by `e` if the nonempty rational fibres on a
locally closed irreducible source are finite unions of affine `e`-planes. -/
def JetImageCodimensionStatement : Prop :=
  ∀ (k J : Type*) [Field k] [IsAlgClosed k] [Finite J] (N e : ℕ)
    (f : J → MvPolynomial J (PowerSeries k)) (Z : Set (space k J N)),
    IsLocallyClosed Z → IsIrreducible Z →
    (∀ y : J × Fin N → k, UnionOfPlanes e
      {z | point (RingHom.id k) z ∈ Z ∧ evalJet N f z = y}) →
    IsConstructible (jetMorphism N f '' Z) ∧ IsIrreducible (jetMorphism N f '' Z) ∧
      schemeCodim (jetMorphism N f '' Z) = schemeCodim Z + (e : ℕ∞)

end Langlands.AffineJet
