import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteOfDyadic
import Langlands.Covering.KazhdanPatterson.KPQuadraticExceptionalWhittakerUpperBoundProof

namespace Langlands.KazhdanPatterson

universe u

/-- Spherical Whittaker rank one on compact-finite vectors for covers of degree at most two. -/
theorem kpThetaSphericalWhittakerRankOneKFiniteSmallDegree :
    KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement.{u} :=
  kpThetaSphericalWhittakerRankOneKFiniteOfDyadic.{u}
    kpQuadraticExceptionalWhittakerUpperBound.{u}

end Langlands.KazhdanPatterson
