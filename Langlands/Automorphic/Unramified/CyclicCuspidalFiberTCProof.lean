import Langlands.Automorphic.Unramified.CyclicCuspidalFiberReduction
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.Factors.CuspidalPartialPairOrderOneTCProof

/-! # The cyclic cuspidal fibre from totally complex pair theory -/

universe uF uE uS uT

namespace Langlands.Automorphic.Unramified

open Langlands.Global

/-- The boundary and order-one comparisons over the lower field supply the
analytic premises of the cyclic fibre argument. -/
theorem cyclicCuspidalFiberTC : CyclicCuspidalFiberTCStatement.{uF, uE, uS, uT} := by
  intro F E _ _ _ _ _ _ _ _ _
  apply cyclicCuspidalFiberAtReduction F E (cuspidalPairBoundaryNonvanishingTC F)
  · obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).1
    exact ⟨η, hη.isTrivialOnNorm,
      (HeckeCharacter.cyclicNormKernelUnramifiedOrder F E η hη).mono fun _ h w => (h.2 w).2⟩
  · intro r T V hT hV P R S hP hR L hL
    obtain ⟨hDual, hNondual⟩ :=
      cuspidalPartialPairOrderOneTC F r r T V hT hV P R S hP hR L hL
    refine ⟨fun h => hDual ⟨rfl, h⟩, fun h => hNondual ?_⟩
    rintro ⟨_, h'⟩
    exact h h'

end Langlands.Automorphic.Unramified
