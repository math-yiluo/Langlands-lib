import Langlands.BaseChange.CoefficientCharacterFormulaReduction
import Langlands.BaseChange.CoefficientProductAbsoluteConvergenceReduction
import Langlands.BaseChange.EllipticCoefficientTraceReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBound
import Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrability
import Langlands.BaseChange.SquareIntegrableCoefficientNonellipticVanishing
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-!
# The elliptic part of the trace of a square-integrable coefficient of `GL_n`, proof

This module proves `Langlands.BaseChange.EllipticCoefficientTraceStatement`
(`ellipticCoefficientTrace`). Let `F` be a nonarchimedean local field of characteristic zero,
`n > 0`, and `ρ` and `π` irreducible representations of `GL_n(F)`, square-integrable modulo
the center `Z`, with the same unitary central character. The product of
the regular elliptic character values of `ρ` with a conjugate smooth coefficient of `π`,
extended by zero, is integrable on `G / Z`. Its integral is `d⁻¹ conj ℓ(v)` if `ρ ≅ π` and `0`
otherwise.

The proof assembles four Library results. Local integrability of the character gives a
character function. Clozel's character bound and weighted coefficient integrability give
absolute convergence of the product. Averaging over a compact open subgroup `H` fixing `v`
replaces the character factor by the trace coefficient `ψ^ρ_H(g) = trace(e_H ρ(g) e_H)`, with
the same conjugate coefficient and measure; this is the character formula. Schur orthogonality
evaluates the trace pairing, and nonelliptic vanishing leaves only the elliptic part.

L. Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in *Harmonic Analysis on Reductive Groups*, Progress in Mathematics 101 (1991), §3:
Corollary 3 to Theorem 2, Proposition 4, Corollary 4, Proposition 5 (i) and the proof of
Theorem 3, printed pp. 106–111.
-/

namespace Langlands.BaseChange

/-- **The elliptic trace identity for a square-integrable coefficient** (Clozel 1991, §3).
Let `F` be a nonarchimedean local field of characteristic zero and `n > 0`. For irreducible
representations `ρ` and `π` of `GL_n(F)`, square-integrable modulo the center `Z` with the same
unitary central character, the product of the regular elliptic character values
of `ρ` with a conjugate coefficient of `π`, extended by zero, is integrable on `G / Z` and has
integral `d⁻¹ conj ℓ(v)` if `ρ ≅ π` and `0` otherwise. -/
theorem ellipticCoefficientTrace.{u, uV} : EllipticCoefficientTraceStatement.{u, uV} :=
  ellipticCoefficientTraceReduction
    (squareIntegrableCoefficientCharacterFormulaReduction
      (characterLocalIntegrability_of_twisted twistedCharacterLocalIntegrability)
      (squareIntegrableCoefficientProductAbsoluteConvergenceReduction
        squareIntegrableCharacterDiscriminantBound.{u, uV}
        squareIntegrableCoefficientDiscriminantIntegrability.{u, uV}))
    squareIntegrableCoefficientNonellipticVanishing

end Langlands.BaseChange
