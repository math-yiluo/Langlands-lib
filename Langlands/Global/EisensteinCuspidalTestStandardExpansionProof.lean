import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningReduction
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicIntertwiningRestrictedCuspidalTestContinuationProof

/-! # Continued cuspidal-test expansions for standard parabolics (proof)

Bernstein–Lapid, §6.10, (6.18), with Theorem 2.3 (3) and §8.6. This file proves
`EisensteinCuspidalTestStandardExpansionStatement`: for a standard parabolic `P_I` and a
maximal compact subgroup in good position, the norm-one Levi tests along a standard `P_J` of the
Eisenstein series `E(φ, λ)` are, for sufficiently regular `λ`, finite sums of tests of twisted
functions with coefficients meromorphic in `λ ∈ X^*(P_I) ⊗ ℂ` and with poles along the root
hyperplanes of `P_I`. -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, §6.10, (6.18), with Theorem 2.3 (3) and §8.6.** The continued
cuspidal-test expansion for standard parabolics. The reduction
`eisensteinCuspidalTestStandardExpansionReduction` combines the tested constant-term formula
`eisensteinCuspidalTestIntertwiningExpansion` with the continuation of the tested intertwining
terms `intertwiningRestrictedCuspidalTestContinuation`. -/
theorem eisensteinCuspidalTestStandardExpansion :
    EisensteinCuspidalTestStandardExpansionStatement.{u} :=
  eisensteinCuspidalTestStandardExpansionReduction eisensteinCuspidalTestIntertwiningExpansion
    intertwiningRestrictedCuspidalTestContinuation

end Langlands.Global
