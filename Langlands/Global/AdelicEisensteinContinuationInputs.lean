import Langlands.Automorphic.GroupSchemeArithmeticHarishChandraInduction
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicCuspidalExponentNonexistenceReduction
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicEisensteinContinuationFromEquations
import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionReduction
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicParabolicReproducingKernelProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction

universe u

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

private theorem parabolicFiniteness : ParabolicHarishChandraFinitenessStatement.{u} :=
  parabolicHarishChandraFiniteness_of_arithmetic_and_center
    (arithmeticHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction)
    parabolicLeviCenterRestriction

private theorem twistAutomorphy : ParameterTwistAutomorphyStatement.{u} :=
  parameterTwistAutomorphy_of_centerFinite
    (parameterTwistCenterFiniteReduction parabolicLeviCenterRestriction)

/-- The induced Harish-Chandra equations and continuous cuspidal projections imply Eisenstein
continuation in the uniform-growth Fréchet spaces. -/
def EisensteinMeromorphicContinuationFromProjectionsStatement : Prop :=
  InducedHarishChandraEquationsStatement.{u} →
    ContinuousCuspidalProjectionExistenceStatement.{u} →
    EisensteinMeromorphicContinuationStatement.{u}

/-- A continuous cuspidal projection suffices for the cuspidal test system. -/
theorem eisensteinCuspidalTestSystem_of_continuousCuspidalProjection
    (hContinuous : ContinuousCuspidalProjectionExistenceStatement.{u}) :
    EisensteinCuspidalTestSystemStatement.{u} := by
  have hProjection :=
    cuspidalProjectionDecompositionReduction constantTermAutomorphy
      (cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant parabolicCuspidalVanishing
        parabolicReproducingKernel hContinuous)
      parabolicCuspidalVanishing
      (automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness parabolicFiniteness)
  have hExpansion :=
    eisensteinUniformCuspidalExpansion_of_parabolicHarishChandraFiniteness parabolicFiniteness
  have hLeading := leadingCuspidalInjectivityReduction parabolicCuspidalVanishing
    (cuspidalExponentAscent_of_boundedness cuspidalExponentBoundedness
      parabolicCuspidalVanishing constantTermAutomorphy)
  exact eisensteinCuspidalTestSystem_of eisensteinStandardization hExpansion
    (eisensteinRegularUniqueness_of hLeading hProjection hExpansion twistAutomorphy
      (eisensteinRegularAutomorphyReduction twistAutomorphy))
    hProjection leviCuspFormPairingMajorant twistAutomorphy

/-- Induced Harish-Chandra equations and continuous cuspidal projections suffice for Eisenstein
continuation in the uniform-growth Fréchet spaces. -/
theorem eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection
    : EisensteinMeromorphicContinuationFromProjectionsStatement.{u} :=
  fun hInduced hContinuous =>
    eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests hInduced
      (eisensteinCuspidalTestSystem_of_continuousCuspidalProjection hContinuous)

end Langlands.Global
