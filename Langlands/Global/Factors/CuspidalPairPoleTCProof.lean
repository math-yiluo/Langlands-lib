import Langlands.Global.Factors.CuspidalPairPartialGammaEquationTCProof
import Langlands.Global.Factors.CuspidalPairPartialGammaTCReduction
import Langlands.Global.Factors.CuspidalPairPoleComplexRestrictionProof
import Langlands.Global.Factors.CuspidalPairPoleTCRemainingInputs

/-! # Poles and vertical-strip bounds of completed cuspidal pair L-functions over totally complex fields -/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global.CuspidalPairPoles

open RankinSelbergGlobal

/-- The pole profile and vertical-strip bounds of completed cuspidal pair L-functions
over totally complex number fields, with existence of the local data. -/
theorem cuspidalPairPoleTC : CuspidalPairPoleTCStatement.{u, uQ} := by
  apply cuspidalPairPoleTCRemainingInputs _
    complexOrdinaryNormalizedGeneration
    (fun F _ _ _ _ => infiniteWhittakerSliceModelAt_of_isTotallyComplex F)
    complexPlaceWhittakerRestrictionSurjectivity
  exact cuspidalPairPartialGammaTCReduction cuspidalPairPartialGammaEquationTC

end Langlands.Global.CuspidalPairPoles
