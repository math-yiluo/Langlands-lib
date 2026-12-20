import WeilConjectures.PoincareDuality.Poincare

/-! # A section of the smooth trace -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

/-- A section of a smooth map supplies a right inverse to the smooth trace,
including the relative dimension shift and Tate twist. -/
def SmoothTraceSectionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X S : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (p : X ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d p.left] (s : S ⟶ X),
    s ≫ p = 𝟙 S → ∃ σ : 𝟙_ _ ⟶ (boundedConstructibleLowerShriek ℓ p).obj
        (boundedConstructibleTateTwist ℓ X d (2 * d)),
      σ ≫ AlgebraicGeometry.ProEtale.CondensedRing.trace ℓ p d = 𝟙 _

end Langlands.Geometry
