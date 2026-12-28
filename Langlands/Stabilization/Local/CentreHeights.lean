import Langlands.Stabilization.Local.EpsilonLift

/-! # Finite-place heights modulo the fixed split centre -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Local.CentreHeights

open Endoscopy.SimultaneousTransfer Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

/-- The realized twisted height group is finitely generated. A fixed split
centre exists, and every such centre gives finitely many height classes. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    Module.Finite ℤ (HeightImage M.α) ∧ Nonempty (TwistedSplitComponent M.α) ∧
      ∀ A : TwistedSplitComponent M.α, EpsilonLift.FiniteHeights A

end Langlands.Stabilization.Local.CentreHeights
