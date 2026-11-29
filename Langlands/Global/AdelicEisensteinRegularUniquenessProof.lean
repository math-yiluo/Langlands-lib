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
import Langlands.Global.AdelicEisensteinRegularAutomorphyProof
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicParabolicReproducingKernelProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction

/-! # Uniqueness of convergent Eisenstein series from their cuspidal components -/

universe u

set_option autoImplicit false

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- Bernstein–Lapid (6.21)–(6.22) for a finite family, with one regularity threshold
for all coefficient vectors. -/
theorem eisensteinRegularUniqueness : EisensteinRegularUniquenessStatement.{u} := by
  have hVanishing := parabolicCuspidalVanishing.{u}
  have hConstantTerm := constantTermAutomorphy.{u}
  have hAscent :=
    cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness hVanishing hConstantTerm
  have hInjectivity := leadingCuspidalInjectivityReduction hVanishing hAscent
  have hCenter := parabolicLeviCenterRestriction.{u}
  have hFiniteness := parabolicHarishChandraFiniteness_of_arithmetic_and_center
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction hCenter) hCenter
  have hExponents := automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness hFiniteness
  have hExistence := cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant hVanishing
    parabolicReproducingKernel continuousCuspidalProjectionExistence
  have hProjection :=
    cuspidalProjectionDecompositionReduction hConstantTerm hExistence hVanishing hExponents
  have hTwist := parameterTwistAutomorphy_of_centerFinite
    (parameterTwistCenterFiniteReduction hCenter)
  exact eisensteinRegularUniqueness_of hInjectivity hProjection eisensteinUniformCuspidalExpansion
    hTwist eisensteinRegularAutomorphy

end Langlands.Global
