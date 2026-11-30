import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicCuspidalProjectionDecompositionReduction
import Langlands.Global.AdelicCuspidalProjectionExistenceProof
import Langlands.Global.AdelicEisensteinContinuationFromEquations
import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinFunctionalEquationRegularComparisonReduction
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinRegularUniquenessProof
import Langlands.Global.AdelicEisensteinStandardFamilyComparisonProof
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionProof
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicLeviCuspFormRapidDecayProof
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFinite
import Langlands.Global.CuspidalTestExpansion.Reduction

/-! # The functional equation of Eisenstein series -/

universe u

namespace Langlands.Global

open Langlands.Automorphic.GroupSchemeFunctions

/-- The functional equation of Eisenstein series, Bernstein–Lapid, Theorem 2.3 (4), over number
fields: `E(M(w, λ)φ, wλ) = E(φ, λ)` for parabolics `P` and `Q` with Weyl-conjugate Levi
components, in the form of `EisensteinFunctionalEquationStatement`, which applies to all scalar
meromorphic functions agreeing with the convergent series and integrals for regular parameters.
The proof composes Library theorems and uses no hypothesis. -/
theorem eisensteinFunctionalEquation : EisensteinFunctionalEquationStatement.{u} := by
  -- Exponent decompositions and cuspidal projections of automorphic functions.
  have hExponents : AutomorphicExponentDecompositionStatement.{u} :=
    automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness
      parabolicHarishChandraFiniteness
  have hProjection : CuspidalProjectionDecompositionStatement.{u} :=
    cuspidalProjectionDecompositionReduction constantTermAutomorphy cuspidalProjectionExistence
      parabolicCuspidalVanishing hExponents
  -- The cuspidal test expansion (6.20) in the region of convergence.
  have hTestExpansion : ConvergentCuspidalTestExpansionStatement.{u} :=
    convergentCuspidalTestExpansionReduction constantTermAutomorphy hExponents
      leviCuspFormRapidDecay
  -- Meromorphic continuation of Eisenstein series, Theorem 2.3 (1).
  have hTwist : ParameterTwistAutomorphyStatement.{u} :=
    parameterTwistAutomorphy_of_centerFinite parameterTwistCenterFinite
  have hTests : EisensteinCuspidalTestSystemStatement.{u} :=
    eisensteinCuspidalTestSystem_of eisensteinStandardization eisensteinUniformCuspidalExpansion
      eisensteinRegularUniqueness hProjection leviCuspFormPairingMajorant hTwist
  have hContinuation : EisensteinMeromorphicContinuationStatement.{u} :=
    eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests inducedHarishChandraEquations
      hTests
  -- The comparison on a regular patch for standard data and finite families.
  have hStandard : StandardEisensteinFamilyComparisonStatement.{u} :=
    standardEisensteinFamilyComparisonReduction hContinuation leadingCuspidalInjectivity
      hTestExpansion hProjection leviCuspFormPairingMajorant
  -- Passage to arbitrary data, then scalar continuation from the patch.
  exact eisensteinFunctionalEquationRegularComparisonReduction
    (eisensteinRegularComparisonPassage Langlands.Geometry.Building.bruhatTitsAvailability
      hStandard rootPresentationRegularityComparison)

end Langlands.Global
