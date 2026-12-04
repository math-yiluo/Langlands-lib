# The regularized Levi integral of square-integrable forms: a reduction

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableReduction`,
namespace `Langlands.Global`.

## Mathematical content

`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` (Lapid 2011, §5.2, p.320) says:
for forms `φ`, `ψ ∈ A^2_Q` and parameters `λ`, `λ'`, the inner product `(φ, ψ)_Q` is a value at
`ω = 0` of the meromorphic continuation of the Levi integral of the twisted forms `φ_λ`, `ψ_{λ'}`
with the exponents `λ + ρ_Q`, `λ' + ρ_Q`, for `T` beyond a threshold. This module derives it from
three propositions:

- `RegularizedTruncatedInnerProductPolyExpStatement` (Lapid's Lemma 5 (2), p.321);
- `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`: the Levi integral of
  `φ`, `ψ` with the exponents `ρ_Q` converges absolutely on a neighbourhood of `ω = 0`;
- `LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement`: its value at `ω = 0` is
  `(φ, ψ)_Q`.

## Declarations

- `leviRegularizedTruncatedInnerProductSquareIntegrable_of_value`: the three propositions imply
  `LeviRegularizedTruncatedInnerProductSquareIntegrableStatement`.

## Proof

Fix the data of the statement. Take the thresholds `c₁` of
`exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable` (module
`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableContinuation`, which
uses the PolyExp and the convergence statements), `c₂` of the convergence statement and `c₃` of
the value statement, and put `c₀ = max(c₁, max(c₂, c₃))`. Fix `S`, `μ_M`, `e`, `β`, `φ`, `ψ`,
`λ`, `λ'` and `T` with `c₀ < α(T)` for every simple relative root `α`.

1. `exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable` gives a value of the
   continuation of the Levi integral of `φ`, `ψ` (exponents `ρ_Q`) at some point.
2. The convergence statement gives a set `W ∋ 0`, open in linear coordinates, on which this
   Levi integral converges absolutely.
3. `ArthurTruncation.hasRegularizedLeviTruncatedInnerProduct_parameterTwist_of_convergent`
   (module `Langlands.Global.AdelicLeviTwistedPairingParameterTwist`) turns 1 and 2 into the
   statement that the value at `0` of the Levi integral of `φ`, `ψ` is a value at `ω = 0` of the
   continuation of the Levi integral of the twisted data `(λ + ρ_Q, λ' + ρ_Q, φ_λ, ψ_{λ'})`: the
   twist does not change the integrands, and the continuation, holomorphic at `0 ∈ W`, agrees
   there with the convergent integral.
4. The value statement replaces the value at `0` of the Levi integral by
   `inducedInnerProduct K (hK S).isCompact … μM e β φ ψ`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`): §5.2 (p.320) and Lemma 5 (2) (p.321).

Provenance: derived. The decomposition of the statement into the continuation, the convergence
near `0` and the value at `0` is internal; Lapid states the result in one sentence.
