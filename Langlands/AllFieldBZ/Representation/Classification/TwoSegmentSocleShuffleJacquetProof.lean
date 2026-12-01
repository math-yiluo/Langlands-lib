import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentShuffleAssembly

/-! The two-segment shuffle multiplicities with the individual Jacquet formula supplied. -/

namespace Langlands.AllFieldBZ.Classification

universe uF uV uW

/-- The uniform-block Jacquet shuffle formula for two segment socles. -/
theorem twoSegmentSocleShuffleJacquet (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    TwoSegmentSocleShuffleJacquetStatement.{uF,uV,uW} T :=
  TwoSegmentShuffle.twoSegmentSocleShuffleJacquet.{uF,uV,uW} F T
    (segmentFullJacquet.{uF,uV} F T)

end Langlands.AllFieldBZ.Classification
