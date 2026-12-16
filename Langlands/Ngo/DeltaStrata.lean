import Langlands.AlgebraicGeometry.SchemeGeometricComponentCountStatement

/-!
# Defect functions on geometric points and their level sets

The pointwise operations in Ngô §§5.6–7, including passage to arbitrary
scheme points and restriction to the pointed anisotropic locus.
-/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)

universe u

namespace Langlands.Ngo

/-- The level set of the defect on the parameter scheme. -/
def deltaStratum {A : Scheme.{u}} (δ : A → ℕ) (d : ℕ) : Set A :=
  {a | δ a = d}

/-- Pullback along the projection from the pointed anisotropic open. -/
def pointedAnisotropicDeltaStratum {P A : Scheme.{u}} (p : P ⟶ A) (δ : A → ℕ)
    (d : ℕ) : Set P :=
  p ⁻¹' deltaStratum (A := A) δ d

/-- A natural number assigned to every geometric point of `A`. -/
abbrev GeometricDeltaFunction (A : Scheme.{u}) :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K], (Spec (CommRingCat.of K) ⟶ A) → ℕ

/-- The value at a scheme point, evaluated over an algebraic closure of its residue field. -/
noncomputable def deltaAtPoint (A : Scheme.{u}) (D : GeometricDeltaFunction A) (x : A) : ℕ :=
  D (AlgebraicClosure (A.residueField x)) (componentCountGeometricPoint x)

/-- Invariance of the geometric defect under extension of algebraically closed fields. -/
def DeltaExtensionInvariant (A : Scheme.{u}) (D : GeometricDeltaFunction A) : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (a : Spec (CommRingCat.of K) ⟶ A) (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
    D L (e ≫ a) = D K a

/-- Geometric lifts detect the defect of any scheme point and of its pullbacks. -/
def DeltaGeometricPointStatement : Prop :=
  ∀ (A : Scheme.{u}) (D : GeometricDeltaFunction A), DeltaExtensionInvariant A D →
    (∀ (x : A) (d : ℕ), x ∈ deltaStratum (A := A) (deltaAtPoint A D) d ↔
      ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (a : Spec (CommRingCat.of K) ⟶ A),
        a (IsLocalRing.closedPoint K) = x ∧ D K a = d) ∧
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A),
      deltaAtPoint A D (a (IsLocalRing.closedPoint K)) = D K a) ∧
    (∀ (P : Scheme.{u}) (p : P ⟶ A) (K : Type u) [Field K] [IsAlgClosed K]
        (b : Spec (CommRingCat.of K) ⟶ P) (d : ℕ),
      b (IsLocalRing.closedPoint K) ∈ pointedAnisotropicDeltaStratum p (deltaAtPoint A D) d ↔
        D K (b ≫ p) = d)

end Langlands.Ngo
