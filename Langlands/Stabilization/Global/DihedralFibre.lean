import Langlands.Stabilization.Global.DihedralComparison
import Langlands.Galois.FrobeniusDensity

/-! # The fibre of a dihedral class from geometric Frobenius values -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Global Langlands.GaloisRepresentation
open scoped Classical

namespace Langlands.Stabilization.Global
universe w

namespace Dihedral
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} {D : Type} (B : HeckeSystem X D) (S : Finset (FinitePlace F))

/-- The quadratic fields of the active data, the torus coordinates, and the
adjoint trace on the common target of their unramified embeddings. -/
structure QuadraticCoordinates where
  field : D → IntermediateField F (AlgebraicClosure F)
  degree : ∀ d ∈ B.active S, Module.finrank F (field d) = 2
  separates : Set.InjOn field ↑(B.active S)
  torus : ∀ d v, FrobeniusClass ((B.Y d).U.L v).toMatrixLGroup → ℂ
  injective : ∀ d ∈ B.active S, ∀ᶠ v in cofinite, Function.Injective (torus d v)
  adjoint : ∀ v, FrobeniusClass (X.U.L v).toMatrixLGroup → ℂ
  matching : ∀ d ∈ B.active S, ∀ᶠ v in cofinite, ∀ hv : v ∉ (B.M d).T.bad,
    ∀ a b, ((B.M d).T.embedding v hv).Matches a b →
      adjoint v b = if globalGeometricFrobenius v ∈ (field d).fixingSubgroup then
        1 + torus d v a + (torus d v a)⁻¹ else -1

variable {B S} {K : Type w} [Field K]

/-- A character of the subgroup for the quadratic field, extended by one
on the other coset. Conjugation there acts by inversion. -/
structure CharacterOn [TopologicalSpace K] (E : IntermediateField F (AlgebraicClosure F))
    (χ : Field.absoluteGaloisGroup F → Kˣ) : Prop where
  continuous : Continuous χ
  mul : ∀ x ∈ E.fixingSubgroup, ∀ y ∈ E.fixingSubgroup, χ (x * y) = χ x * χ y
  outside : ∀ x ∉ E.fixingSubgroup, χ x = 1
  conjugate : ∀ x ∈ E.fixingSubgroup, ∀ s ∉ E.fixingSubgroup, χ (s * x * s⁻¹) = (χ x)⁻¹

/-- The torus coordinates of the class are the character values in the
chosen coefficient embedding at almost all finite places. -/
def QuadraticCoordinates.Reads (Q : QuadraticCoordinates B S) (ι : K →+* ℂ)
    (d : D) (a : Class (B.Y d)) (χ : Field.absoluteGaloisGroup F → Kˣ) : Prop :=
  ∀ (U : Finset (FinitePlace F)) (x : (B.Y d).U.Family U), x.toClass = a.val →
    ∀ᶠ v in cofinite, ∀ hv : v ∉ U,
      Q.torus d v (x.value v hv) = ι (χ (globalGeometricFrobenius v)).val

end Dihedral

open Dihedral in
/-- The only Galois characters over this class are the inverse pair.
In particular the active support condition follows if the contributing
torus classes admit such characters. -/
def DihedralFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {D : Type}
    {B : HeckeSystem X D} {e : D} {c : Dihedral.Class X} (P : Pair B e c)
    {S : Finset (FinitePlace F)} (Q : QuadraticCoordinates B S),
    e ∈ B.active S → Q.field e = P.E →
    ∀ {K : Type w} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
      (ι : K →+* ℂ) (χ : Field.absoluteGaloisGroup F → Kˣ),
      CharacterOn P.E χ → Q.Reads ι e P.first χ → Q.Reads ι e P.second χ⁻¹ →
      χ ≠ χ⁻¹ ∧
      (∀ d ∈ B.active S, ∀ a, (B.M d).T.Related a c → ∀ ψ,
        CharacterOn (Q.field d) ψ → Q.Reads ι d a ψ → d = e ∧ (ψ = χ ∨ ψ = χ⁻¹)) ∧
      ∀ T : B.Classes, (∀ d ∈ B.active S, ∀ a, (B.M d).T.Related a c →
        (∃ h, T d h a ≠ 0) → ∃ ψ, CharacterOn (Q.field d) ψ ∧ Q.Reads ι d a ψ) →
        P.SoleFibre T S

end Langlands.Stabilization.Global
