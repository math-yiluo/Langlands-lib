import Langlands.BaseChange.LocalCyclicBaseChangeReductionProof
import Langlands.BaseChange.SigmaLiftUniqueness
import Langlands.BaseChange.SigmaLiftTwistProof
import Langlands.BaseChange.DiscreteSeriesSigmaLiftReduction
import Langlands.BaseChange.SigmaLiftFibreReduction
import Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair
import Langlands.BaseChange.CuspidalSigmaLiftExistenceProof
import Langlands.BaseChange.CuspidalSigmaLiftConductor
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.GenericSigmaEllipticDiscreteProof
import Langlands.BaseChange.SigmaDiscreteSeriesOrbitDecompositionProof
import Langlands.BaseChange.SigmaLiftSelfPairLFactor
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationOfTwisted
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof

/-!
# Local cyclic base change of prime degree for supercuspidal classes

A proof of input (I3), `Langlands.Henniart.LocalCyclicBaseChangeStatement`, in its weak form:
every cyclic step of p-adic fields of prime degree has a weak cyclic base change on
supercuspidal classes. The proof applies `Langlands.BaseChange.localCyclicBaseChangeReduction`
to proofs of its seven local σ-lift premises, each obtained from published theorems at the
universes of the reduction statement. See the paired Markdown.
-/

namespace Langlands.Henniart

open Langlands.BaseChange Langlands.TraceFormula

universe uK uV

/-- Local cyclic base change of prime degree for supercuspidal classes (input (I3), weak
form; Henniart–Lemaire 2011, II.4.6–II.4.8 and II.4.12), at independent field and
representation-space universes. The seven σ-lift statements are proved at the universes of
`LocalCyclicBaseChangeReductionStatement`: discrete-series lifting from globalization,
cuspidal cyclic lifting, finite elliptic trace separation and the generic σ-elliptic
criterion; the fibre statement from finite elliptic trace separation; the supercuspidal
structure from discrete-series lifting, uniqueness, σ-discrete orbit decomposition and the
self-pair identity; the other four directly. -/
theorem localCyclicBaseChange : LocalCyclicBaseChangeStatement.{uK, uV} :=
  have hUnique : SigmaLiftUniquenessStatement.{uK, uK, uV, uV, uV} := sigmaLiftUniqueness
  have hTwist : SigmaLiftTwistStatement.{uK, uK, uV, uV} := sigmaLiftTwist
  have hSep : EllipticDiscreteTraceSeparationStatement.{uK, uK, uV, uV} :=
    ellipticDiscreteTraceSeparation
  have hDiscrete : DiscreteSeriesSigmaLiftStatement.{uK, uK, uV, uV} :=
    discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion
      (generalLinearDiscreteSeriesGlobalizationOfTwisted :
        GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uV, 0})
      (cuspidalCyclicBaseChangeLiftAnyDegree :
        CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0})
      hSep
      (genericSigmaEllipticDiscrete : GenericSigmaEllipticDiscreteStatement.{uK, uK, uV})
  have hFibre : SigmaLiftFibreStatement.{uK, uK, uV, uV, uV} :=
    sigmaLiftFibre_of_ellipticTraceSeparation hSep
  have hStructure : CuspidalSigmaLiftStructureStatement.{uK, uK, uV, uV} :=
    cuspidalSigmaLiftStructure_from_selfPair hDiscrete hUnique
      (sigmaDiscreteSeriesOrbitDecomposition :
        SigmaDiscreteSeriesOrbitDecompositionStatement.{uK, uK, uV})
      (sigmaLiftSelfPairLFactor : SigmaLiftSelfPairLFactorStatement.{uK, uK, uV, uV})
  have hExistence : CuspidalSigmaLiftExistenceStatement.{uK, uK, uV, uV} :=
    cuspidalSigmaLiftExistence
  have hConductor : CuspidalSigmaLiftConductorStatement.{uK, uK, uV, uV} :=
    cuspidalSigmaLiftConductor
  localCyclicBaseChangeReduction hUnique hTwist hDiscrete hFibre hStructure hExistence
    hConductor

end Langlands.Henniart
