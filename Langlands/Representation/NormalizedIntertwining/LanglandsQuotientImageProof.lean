import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- For weakly decreasing real parts, the longest normalized operator is
holomorphic and its image realizes the Langlands quotient (MW §I.2 (1)). -/
theorem langlandsQuotientImage : LanglandsQuotientImageStatement.{uF, uV} :=
  langlandsQuotientImage_of_temperedHolomorphy temperedHolomorphy

end Langlands.NormalizedIntertwining
