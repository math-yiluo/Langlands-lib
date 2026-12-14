import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalTypeProof

namespace Langlands.KazhdanPatterson

universe u

/-- The finite-place part of Kazhdan–Patterson, Theorem II.2.1.
The residue span is isotypic for the restricted tensor product of the local images. -/
theorem kpThetaFiniteFactorization : KPThetaFiniteFactorizationStatement.{u} :=
  kpThetaFiniteFactorizationFromLocal.{u} kpThetaFiniteComponent kpThetaFiniteLocalTypeStatement

end Langlands.KazhdanPatterson
