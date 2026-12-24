import Langlands.Endoscopy.LocalDuality.InnerFormStableTorusStatement
import Langlands.Endoscopy.LocalDuality.InnerFormTwistStatement
import Langlands.Endoscopy.LocalDuality.TwistedFormStableTorusStatement

/-! # A stable maximal torus from the inner form -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- `InnerFormStableTorusStatement` follows from the existence of the inner form defined by `c`
(`InnerFormTwistStatement`) and of a maximal `F`-torus of a twisted form, read on `K`-points of
`G` (`TwistedFormStableTorusStatement`). -/
def InnerFormStableTorusSplitStatement : Prop :=
  InnerFormTwistStatement.{u} → TwistedFormStableTorusStatement.{u} →
    InnerFormStableTorusStatement.{u}

end Langlands.Endoscopy.LocalDuality
