import Langlands.Stabilization.Local.InductionKernel
import Langlands.Stabilization.Local.CentreInduction

/-! # The compact diagonal formula for the induced twisted character -/

set_option autoImplicit false

namespace Langlands.Stabilization.Local.InductionTrace

universe u

/-- The twisted Iwasawa and kernel formulas give the normalized character
identity for every admissible compact picture in the source chart. -/
def Statement : Prop :=
  TwistedIwasawa.Statement → InductionEntries.Statement → InductionKernel.Statement.{u} →
  CentreInduction.NormalizedTrace.{u}

#check Statement

end Langlands.Stabilization.Local.InductionTrace
