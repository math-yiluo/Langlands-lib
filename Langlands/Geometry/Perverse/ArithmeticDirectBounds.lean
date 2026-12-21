import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Arithmetic weight bounds for direct images and pullback -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Pullback and direct image with proper supports preserve the upper weight bound.
Ordinary derived direct image preserves the lower bound. -/
def ArithmeticDirectBoundsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X Y : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) [LocallyOfFiniteType f.left] [QuasiCompact f.left] [IsSeparated f.left],
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    (∀ L : Db ℓ Y.left, ArithmeticWeightLE ι w Y L →
      ArithmeticWeightLE ι w X ((pull ℓ f.left).obj L)) ∧
    (∀ K : Db ℓ X.left, ArithmeticWeightLE ι w X K →
      ArithmeticWeightLE ι w Y ((boundedConstructibleLowerShriek ℓ f).obj K)) ∧
    ∀ (h : PushStable ℓ f.left) (K : Db ℓ X.left), ArithmeticWeightGE ι w X K →
      ArithmeticWeightGE ι w Y ((push ℓ f.left h).obj K)

end Langlands.Geometry.Perverse
