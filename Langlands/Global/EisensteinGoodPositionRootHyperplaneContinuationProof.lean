import Langlands.Global.AdelicEisensteinGoodPositionRootHyperplaneReduction
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicLeadingCuspidalInjectivityProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneProof

/-! # Eisenstein continuation with root-hyperplane poles for a compact subgroup in good position

For a maximal compact subgroup `K` in good position with respect to a standard parabolic
family (Bernstein–Lapid, §2.1), the Eisenstein series `E(φ, λ)` has one pointwise meromorphic
continuation whose singularities near every point are cleared by a power of one product of
root forms, uniformly in the adelic point (Bernstein–Lapid, Theorem 2.3 and the Corollary of
§8.6). The proof applies the pole-detection reduction
`eisensteinGoodPositionRootHyperplaneReduction` to the four statements it assumes, each proved
in the Library. -/

universe u

namespace Langlands.Global

/-- Bernstein–Lapid, Theorem 2.3 (1), (6) and the Corollary of §8.6, over number fields, for a
maximal compact subgroup in good position. The reduction
`eisensteinGoodPositionRootHyperplaneReduction` detects the poles of the continuation through
its cuspidal tests; its premises are the function-valued continuation
(`eisensteinMeromorphicContinuation`), the injectivity of leading cuspidal components
(`leadingCuspidalInjectivity`), the weighted majorants of cusp forms on standard Levi
subgroups (`leviCuspFormPairingMajorant`) and the root-hyperplane clearing of the cuspidal tests
(`eisensteinCuspidalTestRootHyperplane`). -/
theorem eisensteinGoodPositionRootHyperplaneContinuation :
    EisensteinGoodPositionRootHyperplaneContinuationStatement.{u} :=
  eisensteinGoodPositionRootHyperplaneReduction eisensteinMeromorphicContinuation
    leadingCuspidalInjectivity leviCuspFormPairingMajorant eisensteinCuspidalTestRootHyperplane

end Langlands.Global
