import Langlands.Representation.RealReductive.IntegralBlattnerConstructionStatement
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesStatement
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundStatement
import Langlands.Representation.RealReductive.JacquetWeightTranslationStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Construction of integral Blattner models from the fundamental series,
the unitary bound and regular translation of Jacquet weights. -/
def IntegralBlattnerConstructionReductionStatement : Prop :=
  CompactCartanFundamentalSeriesStatement.{u,v} →
  UnitaryCoinvariantBoundStatement.{u,v,max u v} →
  JacquetWeightTranslationStatement.{u,v,max u v,max u v} →
  IntegralBlattnerConstructionStatement.{u,v,w}

end Langlands.RealReductive
