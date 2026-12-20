import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularCutoffStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteTraceComparisonStatement
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Automorphic.DiscreteHeckeIsolation

/-- The regular cutoff comparison, the discrete-series correspondence and
linear residual Hecke data suffice for discrete trace comparison. -/
def KPRankTwoRegularCutoffReductionStatement : Prop :=
  GeneralLinearResidualSpehHeckeDataStatement.{0} → KPMetaplecticCorrespondenceStatement →
    KPRankTwoRegularCutoffStatement → KPRankTwoDiscreteTraceComparisonStatement

end Langlands.KazhdanPatterson
