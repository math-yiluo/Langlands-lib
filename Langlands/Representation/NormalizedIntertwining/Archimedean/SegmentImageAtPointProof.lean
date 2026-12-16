import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramAtPointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointFromDiscreteDiagramProof

/-! # Inclusion of images at a point in the archimedean segment diagram -/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger, Proposition I.11 (ii), image inclusion at a point over ℝ and ℂ. -/
theorem segmentImageAtPoint : SegmentImageAtPointStatement :=
  segmentImageAtPointFromDiscreteDiagram discreteSeriesSegmentDiagramAtPoint

end Langlands.NormalizedIntertwining.Archimedean
