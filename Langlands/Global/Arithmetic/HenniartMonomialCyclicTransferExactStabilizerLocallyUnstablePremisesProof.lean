import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferLocallyUnstableReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerAuxiliaryRankOneProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityNormalizationProof
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryParityUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParameterUntwistProof
import Langlands.Global.Arithmetic.HarrisProposition48MackeyStepProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyProof
import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParityInheritanceProof
import Langlands.Global.Arithmetic.HarrisProposition48IsobaricInvarianceProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicWeakInductionSupercuspidalProof
import Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof
import Langlands.Automorphic.CuspidalComplexParameterBridgeProof

/-! # Proof of spaced monomial cyclic transfer with the auxiliary twist condition -/

universe uK uW uP

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.Unramified CuspidalPairFunctionalEquation

/-- The one-place spaced Proposition 4.8 and the split-or-unstable lift give constituentwise
transfer under the auxiliary local twist condition. The complex-place comparison yields
restricted B7 for the one-place reduction. -/
theorem henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises :
    HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement.{uK, uW, uP} := by
  intro hMultiplicity hInduction hDescent hSupercuspidal hTower hLift
  have hComplex : RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{0, 0, uP, uP} :=
    restrictedCyclicBaseChangeComplexPlaceCompatibility
  have hB7 := restrictedCyclicWeakBaseChangeComplexPlaceReduction hComplex
  have hSpaced : Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} :=
    Harris.proposition48AuxiliaryRestrictedCyclicReduction
      ⟨Harris.proposition48ExactStabilizerAuxiliaryRankOne,
        Harris.proposition48AuxiliaryParityNormalization,
        Harris.proposition48AuxiliaryParityUntwist,
        Harris.proposition48ExactStabilizerParameterUntwist,
        Harris.proposition48MackeyStep,
        Harris.proposition48ExactStabilizerMackeyInheritance,
        Harris.proposition48ExactStabilizerParityInheritance,
        Harris.proposition48RestrictedCyclicDistinctness,
        Harris.proposition48RestrictedCyclicPrimeBranch,
        Harris.proposition48RestrictedCyclicSingletonBranch,
        hMultiplicity,
        cuspidalSpectralRigidity,
        Harris.proposition48IsobaricInvariance,
        hInduction,
        hDescent,
        cyclicWeakInductionSupercuspidal,
        hSupercuspidal,
        hTower,
        hB7,
        Langlands.Automorphic.cuspidalComplexParameterBridgeTC⟩
  exact henniartMonomialCyclicTransferLocallyUnstableReduction hSpaced hLift

end Langlands.Global
