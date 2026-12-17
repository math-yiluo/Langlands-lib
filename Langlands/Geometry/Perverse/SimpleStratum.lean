import Langlands.Geometry.Perverse.ClosedHeart
import Langlands.Geometry.Perverse.LisseHeart

/-! # The dense smooth stratum of a simple perverse sheaf -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- On the reduced support a simple perverse sheaf is the intermediate extension
of a shifted irreducible lisse sheaf from a dense smooth affine open. -/
def SimpleStratumStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (K : Heart ℓ X) [Simple K],
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsClosedImmersion i)
    (r : PushStable ℓ i) (b : ClosedBounds ℓ i r),
    AlgebraicGeometry.IsReduced Z ∧ IrreducibleSpace Z ∧ Set.range i.base = closedSupport ℓ K.obj ∧
    ∃ (U : Z.Opens) (d : ℕ), Dense (U : Set Z) ∧ IsAffineOpen U ∧ IrreducibleSpace U ∧
      SmoothOfRelativeDimension d (U.ι ≫ i ≫ a) ∧
      ∃ (h : PreservesHeart ℓ U.ι) (I : Heart ℓ U.toScheme ⥤ Heart ℓ Z)
        (A : Heart ℓ U.toScheme) (M : Modules ℓ U.toScheme)
        (hM : ProEtale.IsLocallyFree (coeff ℓ U.toScheme) M),
        IsOpenIntermediate (restrictHeart ℓ U.ι h) I ∧ Simple A ∧ IrreducibleLisse ℓ M ∧
        Nonempty (A.obj ≅ shiftedLisse ℓ d M hM) ∧
        Nonempty (K ≅ (pushHeart ℓ i r b).obj (I.obj A))

end Langlands.Geometry.Perverse
