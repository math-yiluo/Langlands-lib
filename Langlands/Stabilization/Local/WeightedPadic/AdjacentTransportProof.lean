import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLawsProof
import Langlands.Stabilization.Local.WeightedPadic.StandardActionProof
import Langlands.Stabilization.Local.WeightedPadic.StandardCompositionProof
import Langlands.Stabilization.Local.WeightedPadic.StandardReturnProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedRadicalQuotientProof

/-! # Transport of standard operators across one oriented wall -/

namespace Langlands.Stabilization.Local.WeightedPadic

universe u v r

/-- On a dense set of common regular parameters, the wall transport at zero
displacement intertwines the two integrated actions on the fixed spaces. -/
theorem adjacentTransport : AdjacentTransportStatement.{u,v,r} :=
  adjacentTransportReduction.{u,v,r} standardComposition standardReturn
    (standardActionReduction.{u,v,r} twistedRadicalQuotient)

end Langlands.Stabilization.Local.WeightedPadic
