import Langlands.Geometry.Perverse.Basic
import WeilConjectures.PoincareDuality.Verdier
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Verdier duality for a lisse sheaf on a smooth scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A locally free module regarded as a bounded constructible complex in degree zero. -/
abbrev lisseSingle (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} (M : Modules ℓ Y)
    (hM : ProEtale.IsLocallyFree (coeff ℓ Y) M) : Db ℓ Y :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj M,
    boundedConstructible_singleFunctor_obj _ Y 0 M hM.isConstructibleModuleObject⟩

/-- On a smooth scheme of relative dimension `d` the dual of a lisse sheaf
is concentrated in degree `-2d`. Maps to the sheaf correspond to maps from the
tensor product with its dual to the dualizing complex. -/
def LisseVerdierDualStatement : Prop :=
  ∀ (F : Type u) [Field F] [Fact (ringChar F).Prime] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar F ≠ ℓ)] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : Modules ℓ X.left) (hM : ProEtale.IsLocallyFree (coeff ℓ X.left) M),
    let B := lisseSingle ℓ M hM
    let D := verdierDual ℓ (X := X) B
    (∃ N : Modules ℓ X.left, Nonempty (D.obj ≅
      (DerivedCategory.singleFunctor _ (-(2 * d : ℤ))).obj N)) ∧
    ∀ A : Db ℓ X.left, Nonempty ((A ⟶ B) ≃ (D ⊗ A ⟶ dualizingComplex ℓ X))

end Langlands.Geometry.Perverse
