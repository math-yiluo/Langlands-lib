import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicIntertwiningInvertedRootCuspidalTestContinuationProof

/-! # Tested intertwining terms in parameters of `P_I` (proof)

Bernstein–Lapid, Theorem 2.3 (3), §2.2 and §8.6; Mœglin–Waldspurger II.1.6 (iv). This file
proves `IntertwiningRestrictedCuspidalTestContinuationStatement`: for standard indices
`I' ≤ I` and a normalizer point `n` whose Weyl element maps the simple roots in `I` to positive
roots, the cuspidal tests of the intertwining term `[M(n, λ|) φ']_{n λ|}` at restricted
parameters `λ|`, `λ ∈ X^*(P_I) ⊗ ℂ`, continue meromorphically in `λ`, with poles along the root
hyperplanes of `P_I`, and agree with the integral at the regular parameters of `P_I`. -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, Theorem 2.3 (3), §2.2 and §8.6; Mœglin–Waldspurger II.1.6 (iv).** For
`I' ≤ I` and `n` mapping the simple roots in `I` to positive roots, the cuspidal tests of
`[M(n, λ|) φ']_{n λ|}` are finite sums `∑ i, coeff i λ * (test of [Φ i]_{n λ|})` with
coefficients meromorphic in `λ ∈ X^*(P_I) ⊗ ℂ`, with poles along the hyperplanes of the roots of
`A_I` in `U_I`, at every sufficiently regular parameter of `P_I`.

The reduction `intertwiningRestrictedCuspidalTestContinuationReduction` restricts the
continuation in parameters of `P_{I'}` with poles along the roots inverted by `n`, which
`intertwiningInvertedRootCuspidalTestContinuation` proves. -/
theorem intertwiningRestrictedCuspidalTestContinuation :
    IntertwiningRestrictedCuspidalTestContinuationStatement.{u} :=
  intertwiningRestrictedCuspidalTestContinuationReduction
    intertwiningInvertedRootCuspidalTestContinuation

end Langlands.Global
