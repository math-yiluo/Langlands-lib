import Langlands.Geometry.Perverse.ArithmeticMixed
import Langlands.Geometry.Perverse.Basic

/-! # Subobjects and quotients of mixed perverse sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Mixedness of arithmetic perverse sheaves passes to subobjects and
quotients in the whole middle heart. -/
def MixedSubquotientsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (A B : Heart ℓ X.left) (f : A ⟶ B),
    (Mono f → ArithmeticMixed ι X B.obj → ArithmeticMixed ι X A.obj) ∧
    (Epi f → ArithmeticMixed ι X A.obj → ArithmeticMixed ι X B.obj)

end Langlands.Geometry.Perverse
