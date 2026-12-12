import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement

/-! # Reduction of the exponent formula to the correspondence and Jacquet modules -/

namespace Langlands.KazhdanPatterson

/-- The correspondence, linear segment classification and maximal Jacquet lift theorem
imply the exponent and real twist assertions for a quasicuspidal lift. -/
def KPCuspidalLiftExponentReductionStatement : Prop :=
  KPMetaplecticCorrespondenceStatement →
  AllFieldBZ.SegmentHeadSquareIntegrableStatement →
  KPHeadMaximalJacquetLiftStatement →
  KPCuspidalLiftExponentStatement

end Langlands.KazhdanPatterson
