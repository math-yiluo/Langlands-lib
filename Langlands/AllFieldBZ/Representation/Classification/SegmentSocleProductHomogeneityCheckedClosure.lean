import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHomogeneityProof

/-! Actual all-field homogeneity of endpoint-separated segment-socle products. -/

namespace Langlands.AllFieldBZ.Classification

universe uF uV

/-- Zelevinsky's Theorem 6.2 for an arbitrary nonarchimedean local field. -/
theorem segmentSocleProductHomogeneity
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    SegmentSocleProductHomogeneityStatement.{uF,uV} F T :=
  segmentSocleProductHomogeneity_of_derivatives segmentSocleDerivative
    segmentSocleProductHighestDerivative F T

end Langlands.AllFieldBZ.Classification
