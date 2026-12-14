import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerOfKFinite
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPThetaResidueContinuity
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteProof

/-! # Semilocal Whittaker factorization for the exceptional representation -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

universe u

/-- The Whittaker coefficient at elements trivial at the places of `S` factors through
one Whittaker form on the tensor product of the local images at `S`. -/
theorem kpThetaSemilocalWhittakerFactorization :
    KPThetaSemilocalWhittakerFactorizationStatement.{u} :=
  kpThetaSemilocalWhittakerOfKFinite kpThetaFiniteComponentKFinite
    kpThetaResidueContinuity kpThetaSemilocalWhittakerRankOneKFinite

end Langlands.KazhdanPatterson
