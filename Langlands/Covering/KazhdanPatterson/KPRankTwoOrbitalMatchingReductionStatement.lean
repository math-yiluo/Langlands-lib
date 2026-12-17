import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalMatchingStatement

namespace Langlands.KazhdanPatterson

/-- Orbital matching with ordinary occurrences and an archimedean formula
at one normalized finite tuple yields the full labelled matching. -/
def KPRankTwoOrbitalMatchingReductionStatement : Prop :=
  KPRankTwoOrbitalMatchingStatement → KPRankTwoLabelMatchingStatement

end Langlands.KazhdanPatterson
