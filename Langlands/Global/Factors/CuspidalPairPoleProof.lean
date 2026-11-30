import Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.Global.RankinSelberg.RealOrdinaryNormalizedGenerationProof

/-! # Poles and vertical-strip bounds of completed cuspidal pair L-functions -/

universe u uQ

namespace Langlands.Global.CuspidalPairPoles

open RankinSelbergGlobal

/-- The completed L-function of a pair of cuspidal representations trivial on the split
centre exists for every certified choice of factors. It has at most simple poles at `0`
and `1`, has them exactly for an equal-rank contragredient pair, and is bounded in
vertical strips away from the two points. -/
theorem cuspidalPairPole : CuspidalPairPoleStatement.{u, uQ} :=
  cuspidalPairPoleFactorizationInputs archimedeanFactorization
    realOrdinaryNormalizedContinuation realOrdinaryNormalizedGeneration

end Langlands.Global.CuspidalPairPoles
