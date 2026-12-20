import Langlands.Geometry.Perverse.LisseHeart
import Langlands.Geometry.Perverse.OpenIntermediate

/-! # The boundary condition for perverse sheaves with lisse cohomology -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.Geometry.Perverse

/-- On a smooth irreducible affine scheme, a perverse object with lisse
cohomology has no subobject or quotient supported off a nonempty open. -/
def LisseBoundaryStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [IsAffine X] [IrreducibleSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a]
    (K : Heart ℓ X), LisseCohomology ℓ K.obj →
  ∀ (U : Scheme.{u}) [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    (h : PreservesHeart ℓ j), NoBoundary (restrictHeart ℓ j h) K

end Langlands.Geometry.Perverse
