import Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityReduction
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityProof
import Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationProof
import Langlands.Automorphic.IsobaricComplexParameterUnlinkedProof
import Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryProof

/-!
# Complex-place compatibility of cyclic weak base change over a CM field

The theorem `cyclicBaseChangeComplexPlaceCompatibility` proves
`CyclicBaseChangeComplexPlaceCompatibilityStatement` by discharging the six inputs of
`cyclicBaseChangeComplexPlaceCompatibilityReduction` with their proofs in the Library.
-/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global.CuspidalPairFunctionalEquation

/-- For a CM field `F` and a cyclic Galois extension `E/F` of any degree, a cuspidal
realization over `F` with unitary central character and a unitary isobaric weak base change of
it over `E` have corresponding parameters at every complex place of `F` and every place of `E`
above it. -/
theorem cyclicBaseChangeComplexPlaceCompatibility :
    CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW} :=
  cyclicBaseChangeComplexPlaceCompatibilityReduction
    pairFamilyArchimedeanGammaOrder
    isobaricWeakBaseChangeHeckePairMatching
    isobaricWeakBaseChangeComplexParameterStability
    Langlands.LocalFactor.Archimedean.complexWeightTwistIsolation
    isobaricComplexParameterUnlinked
    isobaricComplexParameterUnlinked
    Langlands.Archimedean.complexUnlinkedParameterRecovery

end Langlands.Automorphic.Unramified
