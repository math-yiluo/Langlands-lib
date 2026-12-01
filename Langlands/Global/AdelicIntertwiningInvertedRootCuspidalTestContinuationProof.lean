import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityProof
import Langlands.Global.AdelicIntertwiningContinuationProof
import Langlands.Global.AdelicIntertwiningCocycleProof

/-! # Tested intertwining terms with poles along the inverted roots (proof)

Bernstein–Lapid, Theorem 2.3 (3), §2.2 and §8.6; Mœglin–Waldspurger II.1.6 (iv). This file
proves `IntertwiningInvertedRootCuspidalTestContinuationStatement`: the cuspidal tests of the
intertwining term `[M(n, μ) φ']_{nμ}` continue meromorphically in `μ`, with poles along the
hyperplanes of the roots inverted by `n`, and agree with the integral on the whole tube of
parameters that are regular for the inverted roots. -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (3), §2.2 and §8.6; Mœglin–Waldspurger II.1.6 (iv).** The
cuspidal tests of `[M(n, μ) φ']_{nμ}` are finite sums `∑ i, coeff i μ * (test of [Φ i]_{nμ})`
with coefficients meromorphic in `μ`, with poles along the hyperplanes of the roots inverted by
`n`, on the whole tube of parameters regular for the inverted roots.

The tube reduction `intertwiningInvertedRootTubeReduction` takes the inverted-root expansion of
the operator, obtained by `intertwiningInvertedRootExpansion_of_inputs` from the meromorphic
continuation `intertwiningMeromorphicContinuation` and the cocycle relation
`intertwiningCocycle`, and the convergence of the intertwining integral on the inverted-root
tube, `intertwiningInvertedRootIntegrability`. -/
theorem intertwiningInvertedRootCuspidalTestContinuation :
    IntertwiningInvertedRootCuspidalTestContinuationStatement.{u} :=
  intertwiningInvertedRootTubeReduction
    (intertwiningInvertedRootExpansion_of_inputs intertwiningMeromorphicContinuation
      intertwiningCocycle)
    intertwiningInvertedRootIntegrability

end Langlands.Global
