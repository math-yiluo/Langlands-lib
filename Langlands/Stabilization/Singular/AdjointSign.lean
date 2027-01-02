import Langlands.Stabilization.Singular.GroupSignProduct

/-! # Sign of the adjoint quotient -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

set_option autoImplicit false

/-- Quotienting by the full centre preserves the sign of a reductive group. -/
def AdjointSignStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G A : GroupScheme (Spec (CommRingCat.of F)))
    (q : G ⟶ A), IsAdjointQuotient q → groupSign F G = groupSign F A

end Langlands.Stabilization.Singular
