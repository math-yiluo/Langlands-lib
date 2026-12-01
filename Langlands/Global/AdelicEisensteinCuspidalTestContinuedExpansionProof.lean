import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof
import Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicIntertwiningInvertedRootCuspidalTestContinuationProof

/-! # Continued cuspidal-test expansions of Eisenstein series (proof)

Bernstein–Lapid, §6.10, (6.18), with (6.8), Theorem 2.3 (3) and §8.6. This file proves
`EisensteinCuspidalTestContinuedExpansionStatement`: for a parabolic `P` presented by `r` and a
maximal compact `K` in good position for a standard parabolic family, the norm-one Levi tests of
the constant terms along `P_J` of the Eisenstein series `E_P(φ, λ)` are, for sufficiently regular
`λ`, finite sums of tests of twisted functions, with coefficients meromorphic in `λ` whose poles
lie along the hyperplanes of the root forms of the roots of `A` in the unipotent radical of `P`. -/

universe u

namespace Langlands.Global

/-- **Bernstein–Lapid, (6.18), Theorem 2.3 (3) and §8.6, in cuspidal-test form.** The tests of
`C_J E_P(φ, λ)` against cusp forms of `M_J` are finite sums `∑ i, c i λ * (test of
C_J [Φ i]_{L i λ})` for `R`-regular `λ`, with coefficients meromorphic in linear coordinates on a
common domain and with poles along the root hyperplanes of `r`.

The reduction `eisensteinCuspidalTestContinuedExpansionReduction` takes the passage to a standard
parabolic (`eisensteinCuspidalTestStandardization`), the formula (6.18) for the cuspidal component
of the constant term of a series of a standard parabolic, in its form tested against cusp forms
through (6.8) (`eisensteinCuspidalTestIntertwiningExpansion`), and the continuation of the tested
intertwining terms in restricted parameters. The last is obtained by
`intertwiningRestrictedCuspidalTestContinuationReduction`, which regularizes the coefficients of
the continuation with poles along the inverted roots
(`intertwiningInvertedRootCuspidalTestContinuation`) and composes them with the restriction of
parameters. -/
theorem eisensteinCuspidalTestContinuedExpansion :
    EisensteinCuspidalTestContinuedExpansionStatement.{u} :=
  eisensteinCuspidalTestContinuedExpansionReduction eisensteinCuspidalTestStandardization
    eisensteinCuspidalTestIntertwiningExpansion
    (intertwiningRestrictedCuspidalTestContinuationReduction
      intertwiningInvertedRootCuspidalTestContinuation)

end Langlands.Global
