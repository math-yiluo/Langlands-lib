import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Covering.CentralCoverTorusConstantTermCriterionProof
import Langlands.Covering.KazhdanPatterson.KPCoverTorusCommonDomain
import Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularitiesProof

namespace Langlands.KazhdanPatterson

open Langlands.Covering.CentralCover

universe u

/-- The common domain of holomorphy for compact-finite torus sections on the
adelic Kazhdan–Patterson cover. -/
theorem kpCoverTorusCommonDomain : KPCoverTorusCommonDomainStatement.{u} :=
  kpCoverTorusCommonDomainReduction.{u}
    coverEisensteinTheorem.{u, u} coverTorusConstantTermCriterion.{u, u}
    kpCoverTorusIntertwiningSingularities.{u}

end Langlands.KazhdanPatterson
