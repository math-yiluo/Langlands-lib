import Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionProof
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityProof
import Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationProof
import Langlands.Automorphic.IsobaricComplexParameterUnlinkedProof
import Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryProof

/-! # Restricted complex-place compatibility of cyclic weak base change -/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global.CuspidalPairFunctionalEquation

/-- Every supplied unitary isobaric weak lift in the restricted setting
has the asserted complex-place parameter. -/
theorem restrictedCyclicBaseChangeComplexPlaceCompatibility :
    RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW} :=
  restrictedCyclicBaseChangeComplexPlaceCompatibilityReduction
    pairFamilyArchimedeanGammaOrder
    isobaricWeakBaseChangeHeckePairMatching
    isobaricWeakBaseChangeComplexParameterStability
    Langlands.LocalFactor.Archimedean.complexWeightTwistIsolation
    isobaricComplexParameterUnlinked
    isobaricComplexParameterUnlinked
    Langlands.Archimedean.complexUnlinkedParameterRecovery

end Langlands.Automorphic.Unramified
