import Langlands.Geometry.Perverse.OpenIntermediate
import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Weights under intermediate extension along affine open immersions -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- For an affine open immersion, intermediate extension preserves each
arithmetic weight bound and hence preserves purity of a fixed weight. -/
def AffineIntermediateWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X U : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsAffineHom j.left]
    (h : PreservesHeart ℓ j.left) (I : Heart ℓ U.left ⥤ Heart ℓ X.left),
    IsOpenIntermediate (restrictHeart ℓ j.left h) I → ∀ K : Heart ℓ U.left,
      (ArithmeticWeightLE ι w U K.obj → ArithmeticWeightLE ι w X (I.obj K).obj) ∧
      (ArithmeticWeightGE ι w U K.obj → ArithmeticWeightGE ι w X (I.obj K).obj) ∧
      (ArithmeticPure ι w U K.obj → ArithmeticPure ι w X (I.obj K).obj)

end Langlands.Geometry.Perverse
