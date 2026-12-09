import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeRestrictedInputsReductionStatement
import Langlands.Automorphic.AssociatedSupercuspidalInductionTCProof
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableReduction
import Langlands.Global.Factors.HenniartCompositeMapTCProof
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsTCProof
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesProof
import Langlands.Automorphic.Unramified.CyclicSupercuspidalDescentPairOrders
import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof
import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportProof
import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeLocallyUnstableSupportReductionProof
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentProof
import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableProof

/-!
# Proof: finite-image compatibility from two restricted global inputs

Proves `CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement` by composing
the locally unstable reductions with the restricted cyclic reduction of Harris's
Proposition 4.8 and the premises form of the locally unstable monomial transfer. Two
intermediate reductions are proved on the way: from the spaced Proposition 4.8, strong
cyclic base change on support and the locally unstable transfer, and from the spaced
Proposition 4.8, the unitary support comparison and the locally unstable transfer.
-/

set_option autoImplicit false

universe uK uW uV

namespace Langlands.Henniart

open Global Global.Harris Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup
open Automorphic.Unramified GaloisRepresentation

/-- The finite-image reduction from the spaced exact-stabilizer form of Harris's
Proposition 4.8, strong cyclic base change on support at the universes of the given step,
and the locally unstable monomial transfer. The local fields, Weil carriers and local
automorphic carriers keep independent universe levels. -/
theorem candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedSupportTransfer
    (hSpaced : Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, 0})
    (hStrong : CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, 0, 0})
    (hTransfer : HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, 0}) :
    CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV} :=
  candidateFiniteImageBaseChangeLocallyUnstableReduction.{uK, uW, uV, 0} hSpaced
    associatedSupercuspidalInductionTC.{0, uW, 0, 0}
    relativeCertifiedPoleComparisonsTC.{0, uW, 0} henniartCompositeMapTC.{0, uK, uW, 0, uW}
    BaseChange.sigmaLiftUniqueness.{uK, uK, uV, max uK uV, max uK uV} hStrong hTransfer

/-- The finite-image reduction from the spaced exact-stabilizer form of Harris's
Proposition 4.8, the cyclic base change comparison for unitary supports and the locally
unstable monomial transfer, with all global presentations in universe `0`. -/
theorem candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedComparisonTransfer
    (hSpaced : Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, 0})
    (hUnitary :
      Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, 0, 0})
    (hTransfer : HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, 0}) :
    CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV} :=
  candidateFiniteImageBaseChangeLocallyUnstableSupportReduction.{uK, uW, uV, 0} hSpaced
    associatedSupercuspidalInductionTC.{0, uW, 0, 0}
    relativeCertifiedPoleComparisonsTC.{0, uW, 0} henniartCompositeMapTC.{0, uK, uW, 0, uW}
    BaseChange.sigmaLiftUniqueness.{uK, uK, uV, max uK uV, max uK uV} hUnitary hTransfer

/-- Finite-image compatibility from Theorem 1.2 with multiplicity and restricted regular
cyclic induction. The spaced Proposition 4.8 comes from
`proposition48RestrictedCyclicReduction`, the unitary support comparison from
`cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift` and the locally unstable
transfer from `henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises`;
their other inputs are proved theorems, among them the cuspidal cyclic lift with two split
supercuspidal places, restricted cyclic stable descent, the restricted split-or-unstable
lift and the tower comparison of Hecke components. -/
theorem candidateFiniteImageBaseChangeRestrictedInputsReduction :
    CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement.{uK, uW, uV} :=
  fun hMultiplicity hInduction =>
  candidateFiniteImageBaseChangeCompatibilityReduction_of_spacedComparisonTransfer
    (proposition48RestrictedCyclicReduction.{uK, 0}
      ⟨proposition48ExactStabilizerAuxiliaryRankOne,
        proposition48AuxiliaryParityNormalization,
        proposition48AuxiliaryParityUntwist,
        proposition48ExactStabilizerParameterUntwist,
        proposition48MackeyStep,
        proposition48ExactStabilizerMackeyInheritance,
        proposition48ExactStabilizerParityInheritance,
        proposition48RestrictedCyclicDistinctness,
        proposition48RestrictedCyclicPrimeBranch,
        proposition48RestrictedCyclicSingletonBranch,
        hMultiplicity,
        cuspidalSpectralRigidity,
        proposition48IsobaricInvariance,
        hInduction,
        restrictedCyclicStableDescent.{0, 0, 0, 0},
        cyclicWeakInductionSupercuspidal,
        restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders,
        restrictedTowerBaseChangeHeckeComponent.{0, 0, 0, 0},
        restrictedCyclicWeakBaseChangeComplexPlace,
        Automorphic.cuspidalComplexParameterBridgeTC⟩)
    (Automorphic.IsobaricData.cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift.{uK, uV, 0}
      TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree.{0, 0, 0}
      isobaricWeakBaseChangeLocalSupport.{uK, uV, 0, 0, 0, 0})
    (henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises.{uK, uW, 0}
      hMultiplicity hInduction restrictedCyclicStableDescent.{0, 0, 0, 0}
      restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders
      restrictedTowerBaseChangeHeckeComponent.{0, 0, 0, 0}
      restrictedCyclicPrimeIsobaricLiftSplitOrUnstable.{0, 0, 0, 0})

end Langlands.Henniart
