import Langlands.Geometry.Perverse.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.LocallyFree

/-! # The single sheaf orthogonality criterion for middle truncation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- On a smooth irreducible affine scheme of dimension `d`, maps from the middle
upper bound `d - 1` into a lisse sheaf placed in degree zero vanish. -/
def SmoothOrthogonalityStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [IsAffine X] [IrreducibleSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a]
    (M : Modules ℓ X), ProEtale.IsLocallyFree (coeff ℓ X) M →
  ∀ A : Db ℓ X, le ℓ X ((d : ℤ) - 1) A →
    ∀ f : A.obj ⟶ (DerivedCategory.singleFunctor _ 0).obj M, f = 0

/-- Single sheaf orthogonality on smooth irreducible affines suffices to solve
all the middle truncation problems over the given fields. -/
def SmoothReductionStatement : Prop :=
  SmoothOrthogonalityStatement.{u} → MiddleTruncationStatement.{u}

end Langlands.Geometry.Perverse
