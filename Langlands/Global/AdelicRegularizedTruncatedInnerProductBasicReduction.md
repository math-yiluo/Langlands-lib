# The basic properties of `I_P` from common convergence

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicReduction`, namespace
`Langlands.Global`. It proves one theorem:

- `regularizedTruncatedInnerProductBasic_of_commonConvergence :
  TwistedTruncatedInnerProductCommonConvergenceStatement →
  RegularizedTruncatedInnerProductBasicStatement`.

The conclusion lists four basic properties of the regularized inner product
`I_P(φ, ψ, τ̂_P, T, ω)` (`regularizedTruncatedInnerProduct`). The hypothesis supplies a threshold
for `T` above which, for finite families of automorphic forms `φ_a`, `ψ_b` on
`P(F) U_P(𝔸) \ G(𝔸)`, the integrals defining `I_P(φ_a, ψ_b, τ̂_P, T, ω)` converge absolutely
for all `a`, `b` and all `ω` in one nonempty set open in linear coordinates. Both propositions
use the same setting:
number field, group, torus, cocharacter, maximal compact subgroup, embedding, Haar measure on
`G(𝔸)¹`, standard parabolic `P` and truncation parameter `T`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §5.2, printed p.320 (PDF p.329).
There Lapid defines the regularized inner product as the value of the meromorphic continuation
of the convergent integral `I_P`, following Jacquet–Lapid–Rogawski (H. Jacquet, E. Lapid,
J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12 (1999), 173–240; not
consulted here). The convergence of the integrals for `Re ω` in a translate of a fixed cone is
part of that theory. The reduction itself is internal.

## Proof

Both propositions provide a threshold `c₀` for the truncation parameter, chosen after the group
data and before the standard parabolic and `T`. The proof takes the threshold `c₀` of the
hypothesis as the threshold of the conclusion. After the remaining binders are introduced, each
clause is one theorem of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic` (namespace
`Langlands.Global.ArthurTruncation`).

- Clause 1 (uniqueness of the value): `regularizedTruncatedInnerProduct_eq`.
- Clause 2 (the set of points with a value is open in linear coordinates, and the regularized
  value is holomorphic on it): `isOpen_preimage_setOf_hasRegularizedTruncatedInnerProduct` and
  `isHolomorphicInCoordinatesOn_regularizedTruncatedInnerProduct`.
- Clause 3 uses `hasRegularizedTruncatedInnerProduct_of_convergent` to identify the continuation
  value with the integral on an open convergence set, given a continuation value somewhere.
- Clause 4 (sesquilinearity, for `T` beyond `c₀`): the hypothesis, applied to `T` and to the
  two families `φs`, `ψs`, gives a nonempty set `W`, open in linear coordinates, on which all
  the pairs `(φs a, ψs b)` converge.
  `hasRegularizedTruncatedInnerProduct_linearCombination_of_isAutomorphicOn` then gives the
  value of the continuation for the two linear combinations at `ω₀`, using the supplied
  continuation value at `ω₀` for each pair.

Clauses 1–3 do not use the hypothesis. The theorems need the instance `IsAffine G.X.left`, which
the proof supplies as `isAffine_of_isAffineHom G.X.hom`, as the statement does.
