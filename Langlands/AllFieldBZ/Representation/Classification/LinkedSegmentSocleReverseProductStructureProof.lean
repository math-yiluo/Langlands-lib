import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedSegmentSocleReverseProductStructureProof
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductInduction
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductQuotientHomCheckedClosure
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductHighestDerivativeProof
import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleProof

/-! The two-factor structure for linked segments over a nonarchimedean local field. -/

namespace Langlands.AllFieldBZ.Classification

universe uF uV

/-- Zelevinsky's Proposition 4.6 for two segment socles in reverse order. -/
theorem linkedSegmentSocleReverseProductStructure
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    LinkedSegmentSocleReverseProductStructure.{uF,uV} F T :=
  linkedSegmentSocleReverseProductStructure_of (segmentSocleExistence T)
    (unlinkedSegmentSocleProductIrreducible F T)
    (juxtaposedSegmentSocleReverseProductStructure F T)
    (linkedSegmentSocleReverseProductQuotientHom F T) segmentSocleDerivative
    (segmentSocleProductHighestDerivative F T)

end Langlands.AllFieldBZ.Classification
