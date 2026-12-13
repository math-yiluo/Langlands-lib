import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftStatement
import Langlands.Covering.KazhdanPatterson.KPMeticProductIrreducibilityStatement

namespace Langlands.KazhdanPatterson

/-- Reduction of metic lifting to the essentially square-integrable correspondence,
product irreducibility and compatibility of character lifting with induction. -/
def KPIrreducibleMeticLocalComponentLiftReductionStatement : Prop :=
  KPMetaplecticCorrespondenceStatement →
  KPMeticProductIrreducibilityStatement →
  KPInducedProductLiftStatement →
  KPIrreducibleMeticLocalComponentLiftStatement

end Langlands.KazhdanPatterson
