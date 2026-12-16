import Langlands.Algebra.AffineJet
import Langlands.AlgebraicGeometry.SchemeCodimension
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Locally closed cylinders in affine arc space -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.AffineJet

/-- The affine scheme of jets of length `N` with coordinates indexed by `J`. -/
def space (k J : Type*) [Field k] (N : ℕ) : Scheme :=
  Spec (CommRingCat.of (MvPolynomial (J × Fin N) k))

variable {J k K : Type*} [Field k] [Field K]

/-- The scheme point of a jet over an extension, given by the kernel of evaluation. -/
def point (φ : k →+* K) {N : ℕ} (z : J × Fin N → K) : space k J N :=
  (⟨RingHom.ker (MvPolynomial.eval₂Hom φ z), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial (J × Fin N) k))

/-- Forget the coefficients from degree `M` onwards. -/
def projection (k J : Type*) [Field k] {M N : ℕ} (h : M ≤ N) :
    space k J N ⟶ space k J M :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k)
    (fun ji : J × Fin M => (ji.1, Fin.castLE h ji.2))).toRingHom)

/-- A locally closed locus that cuts out the given cylinder on rational jets. -/
def Realizes (S : Set (J → PowerSeries k)) {N : ℕ} (Z : Set (space k J N)) : Prop :=
  Admissible N S ∧ IsLocallyClosed Z ∧
    ∀ x : J → PowerSeries k, x ∈ S ↔ point (RingHom.id k) (truncate N x) ∈ Z

/-- Codimension computed over all positive levels with a locally closed realization. -/
def arcCodim (S : Set (J → PowerSeries k)) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : 0 < N) (Z : Set (space k J N)) (_ : Realizes S Z), schemeCodim Z

/-- Truncation of affine jets is flat, acts by forgetting coordinates on geometric
points, and preserves the codimension of arbitrary loci under inverse image. -/
def JetProjectionStatement : Prop :=
  ∀ (k J : Type*) [Field k] [Finite J] (M N : ℕ) (h : M ≤ N),
    Flat (projection k J h) ∧
    (∀ (K : Type*) [Field K] (φ : k →+* K) (z : J × Fin N → K),
      projection k J h (point φ z) = point φ (project h z)) ∧
    ∀ Z : Set (space k J M), schemeCodim (projection k J h ⁻¹' Z) = schemeCodim Z

/-- A locally closed cylinder has one locus at each admissible positive level.
These loci are related by inverse image and have the same codimension. -/
def LevelIndependenceStatement : Prop :=
  ∀ (k J : Type*) [Field k] [IsAlgClosed k] [Finite J] (S : Set (J → PowerSeries k))
    (M : ℕ) (_ : 0 < M) (Z : Set (space k J M)), Realizes S Z →
    arcCodim S = schemeCodim Z ∧
    (∀ N : ℕ, 0 < N → Admissible N S → ∃! W : Set (space k J N), Realizes S W) ∧
    ∀ (N : ℕ) (h : M ≤ N) (W : Set (space k J N)),
      Realizes S W ↔ W = projection k J h ⁻¹' Z

end Langlands.AffineJet
