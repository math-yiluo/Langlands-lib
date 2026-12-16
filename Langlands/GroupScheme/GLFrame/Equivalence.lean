import Langlands.GroupScheme.GLFrame.Realization

/-! # The categorical property of a frame realization -/

universe u

namespace Langlands.GroupScheme.GLFrame

/-- Every scheme realization of frames induces an equivalence over each affine base. -/
def EquivalenceStatement : Prop :=
  ∀ (r : ℕ) (F : Realization.{u} r) (R : CommRingCat.{u}), (F.functor R).IsEquivalence

end Langlands.GroupScheme.GLFrame
