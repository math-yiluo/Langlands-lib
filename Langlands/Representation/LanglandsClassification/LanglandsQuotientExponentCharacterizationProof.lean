import Langlands.Representation.LanglandsClassification.LanglandsQuotientExponentCharacterizationFromSecondAdjointnessProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof

/-! # The Langlands quotient among the irreducible subquotients (Renard VII.4.2): proof

Renard 2026, VII.4.2, the sentence after the proof of (i) (printed p.243 / PDF p.249): for a
Langlands triplet `(P = MN, σ, ψ)` and the opposite parabolic `P̄`, an irreducible
subquotient `π` of `i_P^G(σ ⊗ ψ)` is its irreducible quotient if and only if
`ℜ(ψ) ∈ ℜ(Exp(A_M, r_{P̄}^G(π)))`.

The theorem `langlandsQuotientExponentCharacterization` proves
`LanglandsQuotientExponentCharacterizationStatement` by applying the proved reduction
`langlandsQuotientExponentCharacterizationFromSecondAdjointness` (the statement follows from
second adjointness) to the proved second adjointness theorem `leviSecondAdjointness`
(Renard VI.9.6, (VI.9.6.1)).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VII.4.2, remark after the proof of (i): for a Langlands triplet `(P, σ, ψ)` with
split component `A` and a parabolic `P̄` opposite to `P`, an irreducible subquotient `π` of
`i_P^G(σ ⊗ ψ)` is an irreducible quotient of it exactly when `ℜ(ψ)` is the normalized real
part of some normalized exponent of `r_{P̄}^G(π)` along `A`. -/
theorem langlandsQuotientExponentCharacterization :
    LanglandsQuotientExponentCharacterizationStatement.{u, v} :=
  langlandsQuotientExponentCharacterizationFromSecondAdjointness.{u, v}
    leviSecondAdjointness.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
