import Langlands.Shimura.Unitary.HarrisClozelLocalTraceStatement
import Langlands.Shimura.Unitary.HarrisClozelLocalAssociationStatement

namespace Langlands.Shimura.ClozelPadicPlace

/-- Nonvanishing and association on small neighbourhoods suffice for the finite-place pair. -/
def HarrisClozelLocalReductionStatement : Prop :=
  HarrisClozelLocalTraceStatement → HarrisClozelLocalAssociationStatement →
    HarrisClozelTwistedTraceNonvanishing

end Langlands.Shimura.ClozelPadicPlace
