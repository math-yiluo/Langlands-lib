import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction
import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningCocycleReduction
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningRestrictedConvergence
import Langlands.Global.AdelicIntertwiningWeakContinuationProof

/-! # Root-hyperplane singularities of the cuspidal tests of Eisenstein series: proof

Bernstein–Lapid, (6.18) and §8.6: the norm-one Levi pairings of the standard constant terms of
`E(φ, λ)` with cusp forms continue meromorphically, with singularities along root hyperplanes
cleared near every point by one product of root forms, uniformly in the standard Levi, the cusp
form and the adelic point. -/

universe u

namespace Langlands.Global

/-- Bernstein–Lapid, (6.18) and §8.6, for the cuspidal tests of Eisenstein series over number
fields. The intertwining operators continue meromorphically with finite expansions
(`intertwiningFiniteSpan`, `intertwiningWeakMeromorphicContinuation`) and satisfy the cocycle
relation; their coefficient poles lie along inverted-root hyperplanes. With the tested
constant-term formula (6.18) and the passage to standard parabolics, this gives the continued
finite expansion of the cuspidal tests, from which `eisensteinCuspidalTestRootHyperplaneReduction`
obtains one local root product clearing all of them. -/
theorem eisensteinCuspidalTestRootHyperplane :
    EisensteinCuspidalTestRootHyperplaneStatement.{u} := by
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
  exact eisensteinCuspidalTestRootHyperplaneReduction hTestExpansion

end Langlands.Global
