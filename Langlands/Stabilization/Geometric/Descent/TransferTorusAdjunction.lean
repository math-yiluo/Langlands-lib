import Langlands.Stabilization.Geometric.Descent.TransferTorusFamily

/-! # Adjoint connecting maps in global duality for tori -/

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent

/-- Arithmetic input for global descent. A single family per number field
must work for all maps and all torus sequences simultaneously. -/
def TransferTorusAdjunctionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ A : Transfer.TorusFamily F, A.Normalized

end Langlands.Stabilization.Geometric.Descent
