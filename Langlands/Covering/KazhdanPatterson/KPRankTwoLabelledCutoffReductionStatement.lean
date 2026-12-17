import Langlands.Covering.KazhdanPatterson.KPRankTwoLabelledCutoffStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteTraceComparisonStatement
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Automorphic.DiscreteHeckeIsolation

/-- The labelled cutoff comparison, the discrete-series correspondence and
linear residual Hecke data suffice for discrete trace comparison. -/
def KPRankTwoLabelledCutoffReductionStatement : Prop :=
  GeneralLinearResidualSpehHeckeDataStatement.{0} → KPMetaplecticCorrespondenceStatement →
    KPRankTwoLabelledCutoffStatement → KPRankTwoDiscreteTraceComparisonStatement

end Langlands.KazhdanPatterson
