import Langlands.Geometry.Perverse.SeparatedDirectImage

/-! # Affine direct image and the upper middle perverse bound -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The right t-exactness of derived direct image along an affine morphism
(BBD, Théorème 4.1.1), expressed at every integer cut. -/
def AffineUpperStatement : Prop :=
  ∀ (k : Type u) [Field k], IsFiniteOrGeometric k →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
      ∀ (X Y : Scheme.{u}) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
        [IsSeparated a] (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f]
        (h : PushStable ℓ f) (K : Db ℓ Y) (n : ℤ),
        le ℓ Y n K → le ℓ X n ((push ℓ f h).obj K)

end Langlands.Geometry.Perverse
