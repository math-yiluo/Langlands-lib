import Langlands.Stabilization.Singular.GroupSignProduct
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # Sign under a central quotient -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

set_option autoImplicit false

/-- A central fppf quotient of connected reductive groups preserves the sign. -/
def CentralQuotientSignStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (H G : GroupScheme (Spec (CommRingCat.of F)))
    (N : SubgroupFunctor H) (p : H ⟶ G),
    IsConnectedReductive H → IsConnectedReductive G → N ≤ center H →
    RelativeRoot.IsFppfQuotient N p → groupSign F H = groupSign F G

end Langlands.Stabilization.Singular
