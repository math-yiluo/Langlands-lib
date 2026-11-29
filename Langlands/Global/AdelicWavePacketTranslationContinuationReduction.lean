import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicEisensteinContinuationFromEquations
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof
import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinFunctionalEquationRegularComparisonReduction
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicEisensteinPointwiseFromFrechet
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinStandardFamilyComparisonProof
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionReduction
import Langlands.Global.AdelicInducedConvolutionCenter
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicIntertwiningCenterIdealReduction
import Langlands.Global.AdelicIntertwiningConvergentAdjunctionProof
import Langlands.Global.AdelicIntertwiningElementaryChainProof
import Langlands.Global.AdelicIntertwiningFiniteSpanReduction
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicIntertwiningReflectedRegionProof
import Langlands.Global.AdelicIntertwiningRegularSquareIntegrableReduction
import Langlands.Global.AdelicIntertwiningRootFactorizationAssembly
import Langlands.Global.AdelicIntertwiningSmoothSlicesProof
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicNormalizedConvolutionImaginarySpanReduction
import Langlands.Global.AdelicWavePacketTranslationNormBound
import Langlands.Global.LocalWavePacketNormBoundReduction

open scoped CategoryTheory.MonObj

namespace Langlands.Global

open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
  AdelicGroupPoints InfiniteAdelicGroupPoints

/-- Symmetric wave-packet translation follows from normalized Levi center transfer, the
intertwining constant-term difference, inverted-root continuation for cuspidal tests and a
local packet estimate. The local estimate may use pointwise Eisenstein continuation, joint
root-hyperplane control and the square-integrable intertwining expansions. -/
def WavePacketTranslationContinuationReductionStatement : Prop :=
  LeviRestrictionCenterTransferStatement.{0} →
  IntertwiningConstantTermDifferenceStatement.{0} →
  IntertwiningInvertedRootCuspidalTestContinuationStatement.{0} →
  (EisensteinPointwiseContinuationStatement.{0} →
    EisensteinJointRootHyperplaneStatement.{0} → IntertwiningSquareIntegrableExpansionStatement →
    LocalWavePacketNormBoundStatement ∨ LocalWavePacketInnerProductStatement) →
  WavePacketTranslationStatement

private theorem parabolicFiniteness :
    ParabolicHarishChandraFinitenessStatement.{0} :=
  parabolicHarishChandraFiniteness_of_arithmetic_and_center
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
    parabolicLeviCenterRestriction

private theorem imaginaryConvolutionSpan : NormalizedConvolutionImaginarySpanStatement := by
  refine normalizedConvolutionImaginarySpanReduction ?_ parabolicFiniteness
  refine inducedConvolutionUniformCenterReduction adelicEnvelopingCenterConjugation ?_
  intro F _ _ G P M U _ _ p iU l hG hp hU hl hmul d e hGs hMs hcG hcM
  obtain ⟨c, _, hAction⟩ :=
    parabolicLeviCenterRestriction F G P M U p iU l hG hp hU hl hmul hGs hMs hcG hcM 1
  refine ⟨infiniteLeviRestriction (q := p) l 1, c, ?_, hAction⟩
  intro f m
  change f.val (_ * 1) = _
  rw [mul_one]

private theorem leadingCuspidalInjectivity : LeadingCuspidalInjectivityStatement.{0} :=
  leadingCuspidalInjectivityReduction parabolicCuspidalVanishing
    (cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness
      parabolicCuspidalVanishing constantTermAutomorphy)

private theorem exponentDecomposition : AutomorphicExponentDecompositionStatement.{0} :=
  automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness parabolicFiniteness

private theorem projectionDecomposition : CuspidalProjectionDecompositionStatement.{0} :=
  cuspidalProjectionDecompositionReduction constantTermAutomorphy
    (cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant parabolicCuspidalVanishing
      parabolicReproducingKernel continuousCuspidalProjectionExistence)
    parabolicCuspidalVanishing exponentDecomposition

private theorem eisensteinContinuation : EisensteinMeromorphicContinuationStatement.{0} := by
  have hExpansion := eisensteinUniformCuspidalExpansion_of_parabolicHarishChandraFiniteness
    parabolicFiniteness
  have hTwist := parameterTwistAutomorphy_of_centerFinite
    (parameterTwistCenterFiniteReduction parabolicLeviCenterRestriction)
  have hUnique := eisensteinRegularUniqueness_of leadingCuspidalInjectivity
    projectionDecomposition hExpansion hTwist (eisensteinRegularAutomorphyReduction hTwist)
  have hTests := eisensteinCuspidalTestSystem_of eisensteinStandardization hExpansion hUnique
    projectionDecomposition leviCuspFormPairingMajorant hTwist
  exact eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests inducedHarishChandraEquations
    hTests

private theorem eisensteinFunctionalEquation : EisensteinFunctionalEquationStatement.{0} :=
  eisensteinFunctionalEquationRegularComparisonReduction
    (eisensteinRegularComparisonPassage Langlands.Geometry.Building.bruhatTitsAvailability
      (standardEisensteinFamilyComparisonReduction eisensteinContinuation leadingCuspidalInjectivity
        (convergentCuspidalTestExpansionReduction constantTermAutomorphy
          exponentDecomposition leviCuspFormRapidDecay)
        projectionDecomposition leviCuspFormPairingMajorant)
      rootPresentationRegularityComparison)

private theorem intertwiningUnitarity
    (hIntertwining : IntertwiningMeromorphicContinuationStatement.{0}) :
    IntertwiningImaginaryUnitarityStatement := by
  have hCocycle := intertwiningCocycle_of_inputs eisensteinFunctionalEquation hIntertwining
    (eisensteinPointwiseFromFrechet eisensteinContinuation) eisensteinGenericInjectivity
  have hAdjunction := intertwiningContinuedAdjunction_of_inputs intertwiningConvergentAdjunction
    intertwiningReflectedRegionAgreement
  have hRoot := intertwiningRootHyperplane_of_continuation positiveChamberNonempty
    (intertwiningRootFactorizationReduction
      (intertwiningRootFactorization_of_inputs hIntertwining hCocycle intertwiningStandardization
        intertwiningElementaryChain))
  exact intertwiningImaginaryUnitarity_of_inputs
    (intertwiningImaginaryIsometry_of_inputs hAdjunction hCocycle hIntertwining)
    inducedInnerProductGram hRoot

private theorem eisensteinRootHyperplane
    (hInverted : IntertwiningInvertedRootCuspidalTestContinuationStatement.{0}) :
    EisensteinRootHyperplaneStatement.{0} :=
  eisensteinRootHyperplane_of_continuation positiveChamberNonempty
    (eisensteinRootHyperplaneContinuation_of_premises eisensteinContinuation
      leadingCuspidalInjectivity leviCuspFormPairingMajorant
      (eisensteinCuspidalTestRootHyperplaneReduction
        (eisensteinCuspidalTestContinuedExpansionReduction eisensteinCuspidalTestStandardization
          eisensteinCuspidalTestIntertwiningExpansion
          (intertwiningRestrictedCuspidalTestContinuationReduction hInverted)))
      goodPositionIwasawaCompact)

theorem wavePacketTranslationContinuationReduction :
    WavePacketTranslationContinuationReductionStatement := by
  intro hCenter hDifference hInverted hLocal
  have hAuto := intertwiningUniformAutomorphy_of_smoothSlices_of_centerIdeal intertwiningSmoothSlices
    (intertwiningUniformCenterIdealReduction hCenter intertwiningStabilizerModulus)
  have hIntertwining := intertwiningMeromorphicContinuationReduction
    (intertwiningFiniteSpan_of_uniformAutomorphy hAuto parabolicFiniteness)
    (intertwiningWeakMeromorphicContinuation_of_difference eisensteinContinuation hDifference)
  have hUnitary := intertwiningUnitarity hIntertwining
  have hExpansion := intertwiningSquareIntegrableExpansionReduction
    (intertwiningRegularSquareIntegrable_of_automorphy hAuto) hIntertwining hUnitary
  have hRoot := eisensteinRootHyperplane hInverted
  have hJoint := eisensteinJointRootHyperplaneReduction positiveChamberNonempty
    eisensteinContinuation hRoot
  have hEstimate := hLocal (eisensteinPointwiseFromFrechet eisensteinContinuation) hJoint hExpansion
  have hNorm : LocalWavePacketNormBoundStatement := hEstimate.elim id fun hInner =>
    localWavePacketNormBoundReduction hInner hExpansion hUnitary inducedInnerProductGram
  exact wavePacketTranslationNormBoundReduction imaginaryConvolutionSpan eisensteinContinuation
    hRoot hExpansion hNorm

end Langlands.Global
