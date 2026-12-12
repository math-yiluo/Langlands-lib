import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPHeadMaximalJacquetLiftStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement

namespace Langlands.KazhdanPatterson

/-- Reduction of Zou, Proposition 3.16, to the correspondence, linear uniqueness,
maximal Jacquet modules, the cuspidal exponent and the linear segment classification. -/
def KPSegmentHeadCorrespondenceReductionStatement : Prop :=
  KPMetaplecticCorrespondenceStatement → KPLinearLiftUniquenessStatement →
  KPHeadMaximalJacquetLiftStatement → KPCuspidalLiftExponentStatement →
  AllFieldBZ.SegmentHeadSquareIntegrableStatement → KPSegmentHeadCorrespondenceStatement

end Langlands.KazhdanPatterson
