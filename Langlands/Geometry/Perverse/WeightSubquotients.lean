import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Weight bounds on subobjects and quotients of perverse sheaves -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Both arithmetic weight bounds pass to subobjects and quotients in the middle heart. -/
def WeightSubquotientsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (A B : Heart ℓ X.left) (f : A ⟶ B),
    (Mono f → (ArithmeticWeightLE ι w X B.obj → ArithmeticWeightLE ι w X A.obj) ∧
      (ArithmeticWeightGE ι w X B.obj → ArithmeticWeightGE ι w X A.obj)) ∧
    (Epi f → (ArithmeticWeightLE ι w X A.obj → ArithmeticWeightLE ι w X B.obj) ∧
      (ArithmeticWeightGE ι w X A.obj → ArithmeticWeightGE ι w X B.obj))

end Langlands.Geometry.Perverse
