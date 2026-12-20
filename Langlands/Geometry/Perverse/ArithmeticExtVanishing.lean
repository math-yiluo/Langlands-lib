import Langlands.Geometry.Perverse.WeightFiltration

/-! # Arithmetic extension vanishing across a weight gap -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A shifted weight gap greater than one kills arithmetic morphisms.
In degree one any strict gap suffices, in particular for pure factors
in a fixed perverse degree. -/
def ArithmeticExtVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (ι : PadicAlgCl ℓ →+* ℂ),
    (∀ (v w : ℝ) (K M : Db ℓ X.left) (i : ℤ),
      ArithmeticWeightLE ι v X K → ArithmeticWeightGE ι w X M → v + 1 < w + i →
        ∀ f : K ⟶ M⟦i⟧, f = 0) ∧
    ∀ n : ℤ, PureExtVanishing ι X n

end Langlands.Geometry.Perverse
