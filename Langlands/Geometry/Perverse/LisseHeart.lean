import Langlands.Geometry.Perverse.LisseVerdierDual
import Langlands.Geometry.Perverse.GenericLissity
import Mathlib.CategoryTheory.Simple

/-! # Lisse sheaves in the middle heart of a smooth irreducible affine scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A lisse sheaf in ordinary cohomological degree `-d`. -/
def shiftedLisse (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (d : ℕ) (M : Modules ℓ X)
    (hM : ProEtale.IsLocallyFree (coeff ℓ X) M) : Db ℓ X :=
  ⟨(DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M,
    boundedConstructible_singleFunctor_obj _ X _ M hM.isConstructibleModuleObject⟩

/-- Nonzero locally free sheaf with no proper nonzero locally free subsheaf. -/
def IrreducibleLisse (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (M : Modules ℓ X) : Prop :=
  ProEtale.IsLocallyFree (coeff ℓ X) M ∧ ¬ IsZero M ∧
  ∀ N : Modules ℓ X, ProEtale.IsLocallyFree (coeff ℓ X) N →
    ∀ (f : N ⟶ M) [Mono f], f ≠ 0 → IsIso f

/-- On a smooth irreducible affine of dimension `d`, lisse sheaves in degree
`-d` belong to the heart. Every perverse sheaf with lisse cohomology is of
this form, with irreducible lisse sheaf in the simple case. -/
def LisseHeartStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [IsAffine X] [IrreducibleSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a],
    (∀ (M : Modules ℓ X) (hM : ProEtale.IsLocallyFree (coeff ℓ X) M),
      heart ℓ X (shiftedLisse ℓ d M hM)) ∧
    ∀ K : Heart ℓ X, LisseCohomology ℓ K.obj →
      ∃ (M : Modules ℓ X) (hM : ProEtale.IsLocallyFree (coeff ℓ X) M),
        Nonempty (K.obj ≅ shiftedLisse ℓ d M hM) ∧ (Simple K → IrreducibleLisse ℓ M)

end Langlands.Geometry.Perverse
