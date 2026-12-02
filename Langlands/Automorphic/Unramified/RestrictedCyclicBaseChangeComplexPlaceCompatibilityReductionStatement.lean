import Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement
import Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement
import Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement
import Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement

/-!
# Reduction of restricted cyclic base change at complex places to six inputs

Statement only (no proof). The restricted complex-place compatibility of cyclic base change,
`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement`, follows from six statements: the
archimedean gamma order of two families of pairs, the Euler matching of twists by a Hecke
character under isobaric weak base change, the Galois stability of complex-place parameters of a
weak base change, the isolation of one complex place by twists of large weight, the
unlinkedness of the complex-place parameters of unitary isobaric data (over the base field and
over the extension), and the recovery of an unlinked parameter from its exponents. See the
paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- **Reduction of the restricted complex-place compatibility.** The archimedean gamma order of
two pair families (presentations in the spectral universes `uV` over `F` and `uW` over `E`,
index types in `Type`), the Euler matching of twists by a Hecke character under isobaric weak
base change (at the same universes), the Galois stability of the complex-place parameters of an
isobaric weak base change, the isolation of one complex place by twists of large weight (over
the complex places of `F`), the unlinkedness of the complex-place parameters of unitary isobaric
data over `F` and over `E`, and the recovery of an unlinked complex parameter from its two
exponent multisets together imply
`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement` at the universes
`uF`, `uE`, `uV`, `uW`. -/
def RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement : Prop :=
  Langlands.Global.CuspidalPairFunctionalEquation.PairFamilyArchimedeanGammaOrderStatement.{uF,uE,uV,uW,0,0} →
  Langlands.Global.CuspidalPairFunctionalEquation.IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF,uE,uV,uW,0,uV,uW} →
  IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF,uE,uV,uW} →
  Langlands.LocalFactor.Archimedean.ComplexWeightTwistIsolationStatement.{uF} →
  Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement.{uF} →
  Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement.{uE} →
  Langlands.Archimedean.ComplexUnlinkedParameterRecoveryStatement →
  RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF,uE,uV,uW}

end Langlands.Automorphic.Unramified
