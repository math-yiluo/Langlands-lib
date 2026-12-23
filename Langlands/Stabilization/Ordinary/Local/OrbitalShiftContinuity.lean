import Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetection

/-! # Continuity of translated orbital integrals on each fixed quotient -/

open Langlands.Global Langlands.Endoscopy.Global

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Convergence on the local test space implies continuity at the identity
of orbital integrals with left-translated argument, at every place. -/
def OrbitalShiftContinuityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (m : H.Measures), m.Converges → ShiftContinuous m

end Langlands.Stabilization.Ordinary.Local
