import Langlands.Covering.KazhdanPatterson.KPTemperedCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedClassificationStatement
import Langlands.Covering.KazhdanPatterson.KPInducedProductLiftStatement
import Langlands.Covering.KazhdanPatterson.KPCoverLiftUniquenessStatement
import Langlands.Representation.Classification.LocalFieldSquareIntegrableProductTemperedStatement
import Langlands.Representation.Classification.LocalFieldEssentiallyTemperedProductExponentStatement

/-! # Reduction of the essentially tempered correspondence to discrete series and products -/

namespace Langlands.KazhdanPatterson

/-- The implication underlying the full-group case of Zou (2023), Proposition 3.20. -/
def KPTemperedCorrespondenceReductionStatement : Prop :=
  KPMetaplecticCorrespondenceStatement →
  KPTemperedClassificationStatement →
  KPInducedProductLiftStatement →
  KPCoverLiftUniquenessStatement →
  Classification.LocalFieldSquareIntegrableProductTemperedStatement →
  Classification.LocalFieldEssentiallyTemperedProductExponentStatement →
  KPTemperedCorrespondenceStatement

end Langlands.KazhdanPatterson
