import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramPointInputs

/-! # The archimedean image inclusion from the discrete-series point diagram -/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The discrete-series point diagram of Mœglin–Waldspurger §I.8 implies the
image inclusion of §I.11 (ii) over `ℝ` and `ℂ`. -/
def SegmentImageAtPointFromDiscreteDiagramStatement : Prop :=
  DiscreteSeriesSegmentDiagramAtPointStatement → SegmentImageAtPointStatement

end Langlands.NormalizedIntertwining.Archimedean
