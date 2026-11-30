import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction
import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicEisensteinRootHyperplaneCompactReduction
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicIntertwiningCocycleReduction
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningRestrictedConvergence
import Langlands.Global.AdelicIntertwiningWeakContinuationProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof

/-! # Eisenstein continuation with root-hyperplane poles -/

universe u

namespace Langlands.Global

/-- Bernstein–Lapid, Theorem 2.3 (1), (6) and the Corollary of §8.6, over number fields.
There is a pointwise meromorphic continuation of the Eisenstein series on one common domain.
In every linear coordinate system its local root product, exponent, and clearing neighborhood
can be chosen uniformly for all adelic evaluations. -/
theorem eisensteinRootHyperplaneContinuation : EisensteinRootHyperplaneContinuationStatement.{u} := by
  have hIntertwining : IntertwiningMeromorphicContinuationStatement.{u} :=
    intertwiningMeromorphicContinuationReduction intertwiningFiniteSpan
      intertwiningWeakMeromorphicContinuation
  have hCocycle : IntertwiningCocycleStatement.{u} :=
    intertwiningCocycle_of_inputs eisensteinFunctionalEquation hIntertwining
      eisensteinPointwiseContinuation eisensteinGenericInjectivity
  have hExpansion : IntertwiningInvertedRootExpansionStatement.{u} :=
    intertwiningInvertedRootExpansion_of_inputs hIntertwining hCocycle
  have hTestExpansion : EisensteinCuspidalTestContinuedExpansionStatement.{u} :=
    eisensteinCuspidalTestContinuedExpansionReduction eisensteinCuspidalTestStandardization
      eisensteinCuspidalTestIntertwiningExpansion
      (intertwiningRestrictedCuspidalTestFromExpansion hExpansion)
  exact eisensteinRootHyperplaneContinuation_of_premises eisensteinMeromorphicContinuation
    leadingCuspidalInjectivity leviCuspFormPairingMajorant
    (eisensteinCuspidalTestRootHyperplaneReduction hTestExpansion) goodPositionIwasawaCompact

end Langlands.Global
