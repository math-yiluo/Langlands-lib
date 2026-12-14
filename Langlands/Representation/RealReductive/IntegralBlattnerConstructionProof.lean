import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionProof
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundProof
import Langlands.Representation.RealReductive.JacquetWeightTranslationProof

namespace Langlands.RealReductive
universe u v w

/-- A regular parameter with analytically integral half-sum admits a Blattner model
for a connected group, with the carrier in any prescribed universe. -/
theorem integralBlattnerConstruction :
    IntegralBlattnerConstructionStatement.{u,v,w} :=
  integralBlattnerConstructionReduction.{u,v,w}
    compactCartanFundamentalSeries.{u,v}
    unitaryCoinvariantBound.{u,v,max u v}
    jacquetWeightTranslation.{u,v,max u v,max u v}

end Langlands.RealReductive
