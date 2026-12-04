import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductQuotientHomProof
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceProof
import Langlands.AllField.Representation.Geometric.IdentityCellQuotient

/-! The union–intersection map with all geometric and segment inputs supplied. -/

namespace Langlands.AllFieldBZ.Classification

universe uF uV

/-- The actual map for a linked pair over each nonarchimedean local field. -/
theorem linkedSegmentSocleReverseProductQuotientHom
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    LinkedSegmentSocleReverseProductQuotientHom.{uF,uV} F T :=
  linkedSegmentSocleReverseProductQuotientHom_of (segmentOppositeEndpoints.{uF,uV} T)
    (segmentSocleExistence.{uF,uV} T) (divisibleBlockSegmentJacquet.{uF,uV} F T)
    Langlands.AllField.Geometric.identityCellQuotient

end Langlands.AllFieldBZ.Classification
