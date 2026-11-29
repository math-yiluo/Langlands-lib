import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicEisensteinCommonGrowthProof
import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinHarishChandraEquations
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinSystemDominationReduction
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionProof
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicLocalFinitenessCenterStability
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicLocalFinitenessSolutionAutomorphy
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicParabolicReproducingKernelProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicPositiveTorusSplitComponentProof

/-! # Domination of the Eisenstein characterizing system by Ξ_main -/

universe u

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- Bernstein–Lapid, Proposition 8.4 and its proof in the fixed growth spaces. The
characterizing system is analytic, is dominated by `Ξ_main`, and has automorphic solutions.
At regular parameters the solution set is the singleton given by the Eisenstein series. -/
theorem eisensteinSystemDomination : EisensteinSystemDominationStatement.{u} := by
  have hCenter := parabolicLeviCenterRestriction.{u}
  have hArithmetic := arithmeticHarishChandraFiniteness_of_leviCenterRestriction hCenter
  have hFiniteness := parabolicHarishChandraFiniteness_of_arithmetic_and_center hArithmetic hCenter
  have hProjection := cuspidalProjectionDecompositionReduction constantTermAutomorphy
    (cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant parabolicCuspidalVanishing
      parabolicReproducingKernel continuousCuspidalProjectionExistence)
    parabolicCuspidalVanishing
    (automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness hFiniteness)
  have hTwist := parameterTwistAutomorphy_of_centerFinite
    (parameterTwistCenterFiniteReduction hCenter)
  have hInjectivity : LeadingCuspidalInjectivityStatement.{u} :=
    leadingCuspidalInjectivityReduction parabolicCuspidalVanishing
      (cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness
        parabolicCuspidalVanishing constantTermAutomorphy)
  have hUniqueness := eisensteinRegularUniqueness_of hInjectivity hProjection
    eisensteinUniformCuspidalExpansion hTwist (eisensteinRegularAutomorphyReduction hTwist)
  exact eisensteinSystemDomination_of
    (eisensteinHarishChandraEquations_of_induced inducedHarishChandraEquations)
    (eisensteinCuspidalTestSystem_of eisensteinStandardization eisensteinUniformCuspidalExpansion
      hUniqueness hProjection leviCuspFormPairingMajorant hTwist)
    eisensteinCommonGrowth
    parabolicCuspidalVanishing
    (localFinitenessSolutionAutomorphy_of uniformGrowthLocalFiniteness
      (localFinitenessCenterStability_of adelicEnvelopingCenterConjugation))
    positiveTorusSplitComponent

end Langlands.Global
