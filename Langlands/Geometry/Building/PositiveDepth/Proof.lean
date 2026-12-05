import Langlands.Geometry.Building.PositiveDepth.ReductionProof
import Langlands.Geometry.Building.PositiveDepth.LeftContinuityProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphismReductionProof
import Langlands.Geometry.Building.KPMoyPrasadIsomorphismProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerAxiomsProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerDoubleRootProof
import Langlands.Geometry.Building.KPMoyPrasadLieSpanProof
import Langlands.Geometry.Building.MoyPrasadRootBlockIsomorphismProof
import Langlands.Geometry.Building.KPCentralizerModelProof
import Langlands.Geometry.Building.KPAffineRootGroupModelProof
import Langlands.Geometry.Building.TorusFiltration.OrderProof
import Langlands.Geometry.Building.KPMoyPrasadLiePeriodicProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedOfCases
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedIntegerShift
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedDoubleDepthProof
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerDescent

/-! # The positive-depth consumer: proof

The Library's consumer statement `PositiveDepthConsumerStatement` (Kaletha–Prasad
Theorem 13.5.1 (1) and §13.6 for the constructed Moy–Prasad filtrations) follows by composing
`positiveDepthConsumerReduction` with the proved inputs. -/

universe u

namespace Langlands.Geometry.Building

/-- **The positive-depth consumer, unconditionally.** The Moy–Prasad isomorphism for the
constructed filtrations (KP Theorem 13.5.1 (1)), assembled from the root-block and centralizer
components, with the centralizer component descended from `F^ur` to `F`, together with the
span, periodicity and left-continuity of the Lie filtration (KP §13.6). -/
theorem positiveDepthConsumer : PositiveDepthConsumerStatement.{u} :=
  positiveDepthConsumerReduction
    (minimalCongruentMoyPrasadIsomorphismReduction moyPrasadIsomorphismStatement
      minimalCongruentCentralizerAxioms minimalCongruentCentralizerDoubleRoot
      moyPrasadLieSpan
      (minimalCongruentCentralizerIsomorphism_of_unramified
        (minimalCongruentCentralizerUnramifiedIsomorphism_of_cases
          minimalCongruentCentralizerUnramifiedIntegerShiftCase
          minimalCongruentCentralizerUnramifiedDoubleDepthCase.{u})
        Langlands.GroupScheme.IntegralModel.lieLatticeDescent)
      moyPrasadRootBlockIsomorphism
      centralizerModel affineRootGroupModel minimalCongruentOrder)
    moyPrasadLieSpan moyPrasadLiePeriodic moyPrasadLieLeftContinuity

end Langlands.Geometry.Building
