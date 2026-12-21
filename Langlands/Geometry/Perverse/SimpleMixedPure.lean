import Langlands.Geometry.Perverse.ArithmeticVanishing

/-! # Purity of simple mixed perverse sheaves -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- A simple perverse sheaf with a mixed upper weight bound is pure of
some real weight at most that bound. -/
def SimpleMixedPureStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (K : Heart ℓ X.left) [Simple K] (w : ℝ),
    ArithmeticWeightLE ι w X K.obj → ∃ v ≤ w, ArithmeticPure ι v X K.obj

end Langlands.Geometry.Perverse
