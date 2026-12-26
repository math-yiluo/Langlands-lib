import Langlands.Stabilization.Singular.GroupSignProduct

/-! # Trivial signs for quasi-split groups and tori -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A quasi-split group admits a model with constant identity lift, hence has
sign one. Every torus, including a nonsplit torus, is covered by this case. -/
def QuasiSplitSignStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))),
    (IsQuasiSplit G → (∃ m : SignModel F (AlgebraicClosure F) G, ∀ σ, m.c.u σ = 1) ∧
      groupSign F G = 1) ∧ (IsTorus G → IsQuasiSplit G ∧ groupSign F G = 1)

end Langlands.Stabilization.Singular
