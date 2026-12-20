import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Langlands.Stabilization.Elliptic.TorusShaDuality

/-! # The relative Hasse kernel of a maximal torus as a character group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped QuotientGroup

set_option autoImplicit false

/-- Kottwitz (1986), (9.6.3) for a maximal torus, and the factor after division
by the order of the Kottwitz group if the torus is elliptic. -/
def RegularClassCountStatement : Prop :=
  TorusShaDualityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsConnectedReductive G → IsSimplyConnected a.derived →
    let R := NumberFieldHasseKernel.Relative (F := F) a.inclusion
    let C := TorusSha a ⧸ (centreToTorusSha a).range
    Finite R ∧ Finite C ∧ Nonempty (R ≃ AddChar C ℂ) ∧ Nat.card R = Nat.card C ∧
    (IsEllipticTorus a → (Nat.card R : ℚ) / Nat.card (kottwitzGroup a) =
      Coefficient.tauOne (centreAction a) (centreAction_open a) /
        Coefficient.tauOne (torusAction a) (torusAction_open a))

end Langlands.Stabilization.Elliptic
