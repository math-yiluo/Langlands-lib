import Langlands.Automorphic.Unramified.CuspidalDeterminantTwistArithmeticComapProof
import Langlands.Automorphic.Unramified.CuspidalSpectralArithmeticComapProof
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof
import Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeNormTwistProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberTCProof
import Langlands.Automorphic.Unramified.CyclicStableDescentTCFromPrimeAndPairStatement
import Langlands.Automorphic.Unramified.CyclicStableDescentTCReductionProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeTowerProof
import Langlands.Global.Arithmetic.CyclicPrimeNormCharacterRestrictionProof

/-! # Totally complex stable descent from prime descent and pair multiplicity -/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global

/-- The totally complex fibre, character, transfer and attachment theorems
supply the shared premises of the bottom-prime descent argument. -/
theorem cyclicStableDescentTCFromPrimeAndPair :
    CyclicStableDescentTCFromPrimeAndPairStatement.{uF, uE, uV, uW} := by
  intro hprime hprime' hobs hobs' hpairs hpairs'
  exact cyclicStableDescentTCReduction_of_totallyComplexFiber
    hprime hprime' hobs hobs' hpairs hpairs' cyclicCuspidalFiberTC cyclicCuspidalFiberTC
    HeckeCharacter.cyclicPrimeNormCharacterRestriction
    HeckeCharacter.cyclicPrimeNormCharacterRestriction
    isobaricWeakBaseChangeTower isobaricWeakBaseChangeTower isobaricWeakBaseChangeEquivariance
    cuspidalDeterminantTwistArithmeticComap cuspidalWeakBaseChangeNormTwist
    cuspidalSpectralAttachmentExistence cuspidalSpectralAttachmentExistence
    cuspidalSpectralArithmeticComap cuspidalSpectralArithmeticComap

end Langlands.Automorphic.Unramified
