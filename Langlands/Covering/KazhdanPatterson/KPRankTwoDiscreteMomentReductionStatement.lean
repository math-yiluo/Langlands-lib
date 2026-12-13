import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentStatement

namespace Langlands.KazhdanPatterson

/-- Finite component existence and the signed square-norm comparison suffice
for the unconditional summation over the specified family. -/
def KPRankTwoDiscreteMomentReductionStatement : Prop :=
  KPDiscreteFiniteComponentStatement → KPRankTwoDiscreteMomentStatement →
    KPRankTwoDiscreteTraceComparisonStatement

end Langlands.KazhdanPatterson
