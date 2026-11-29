import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicEisensteinContinuationFromEquations
import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionProof
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicParabolicReproducingKernelProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.Factors.CuspidalIsobaricBlockSectionEmbedding

/-! # Automorphy of isobaric sums of cuspidal representations at every place -/

universe u uQ

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- **Getz–Hahn, Theorem 10.7.5.** One irreducible automorphic operator subquotient
realizes the prescribed finite isobaric sums and the real and complex Langlands quotients. -/
theorem cuspidalIsobaricAutomorphy : CuspidalIsobaricAutomorphyStatement.{u, uQ} := by
  have hCenter := parabolicLeviCenterRestriction.{u}
  have hParabolic := parabolicHarishChandraFiniteness_of_arithmetic_and_center
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction hCenter) hCenter
  have hTwist := parameterTwistAutomorphy_of_centerFinite
    (parameterTwistCenterFiniteReduction hCenter)
  have hProjection := cuspidalProjectionDecompositionReduction constantTermAutomorphy
    (cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant parabolicCuspidalVanishing
      parabolicReproducingKernel continuousCuspidalProjectionExistence)
    parabolicCuspidalVanishing
    (automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness hParabolic)
  have hLeading := leadingCuspidalInjectivityReduction parabolicCuspidalVanishing
    (cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness parabolicCuspidalVanishing
      constantTermAutomorphy)
  have hUniqueness := eisensteinRegularUniqueness_of hLeading hProjection
    eisensteinUniformCuspidalExpansion hTwist (eisensteinRegularAutomorphyReduction hTwist)
  have hTests := eisensteinCuspidalTestSystem_of eisensteinStandardization
    eisensteinUniformCuspidalExpansion hUniqueness hProjection leviCuspFormPairingMajorant hTwist
  exact cuspidalIsobaricAutomorphy_of_eisensteinContinuation
    (eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests
      inducedHarishChandraEquations hTests)

end Langlands.Global
