import Langlands.Geometry.Perverse.SeparatedDirectImage

/-! # Relative Artin vanishing in one ordinary degree -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- For a complex concentrated in ordinary degree `b` on a source of dimension
at most `d`, affine direct image satisfies the middle upper bound `b + d`. -/
def AffineArtinStatement : Prop :=
  ∀ (k : Type u) [Field k], IsFiniteOrGeometric k →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
      ∀ (X Y : Scheme.{u}) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
        [IsSeparated a] (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f]
        (h : PushStable ℓ f) (K : Db ℓ Y) (b : ℤ) (d : ℕ),
        K.obj.IsGE b → K.obj.IsLE b → topologicalKrullDim Y ≤ (d : ℕ∞) →
          le ℓ X (b + d) ((push ℓ f h).obj K)

end Langlands.Geometry.Perverse
