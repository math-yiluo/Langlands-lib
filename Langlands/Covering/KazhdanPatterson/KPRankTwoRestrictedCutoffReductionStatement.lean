import Langlands.Covering.KazhdanPatterson.KPRankTwoRestrictedCutoffStatement

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

/-- The normalized restricted integrals, unitary line expansions and
infinite factor traces suffice for the labelled comparison. -/
def KPRankTwoRestrictedCutoffReductionStatement : Prop :=
  KPRankTwoLocalResidualStatement → KPRankTwoRestrictedCutoffStatement →
    KPRankTwoLabelledCutoffStatement

end Langlands.KazhdanPatterson
