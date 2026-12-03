# The basic properties of the regularized Levi integrals from common convergence

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasicReduction`, namespace
`Langlands.Global`. It proves one theorem:

- `leviRegularizedTruncatedInnerProductBasic_of_commonConvergence :
  LeviTwistedTruncatedInnerProductCommonConvergenceStatement →
  LeviRegularizedTruncatedInnerProductBasicStatement`.

The conclusion lists four basic properties of the weighted adelic version of the `K`-average of
Lapid's norm-one Levi integral `I^{M_Q}` (`regularizedLeviTruncatedInnerProduct`). The hypothesis
says that for finite families of automorphic forms `φ_a`, `ψ_b` on `Q(F) U_Q(𝔸) \ G(𝔸)`, the
integrals defining `leviTwistedTruncatedInnerProduct` for `φ_a`, `ψ_b` converge absolutely for
all `a`, `b` and all `ω` in one nonempty set of parameters that is open in linear coordinates.
Both propositions use the same setting: number field, group, torus, cocharacter, maximal compact
subgroup, embedding, standard parabolic `Q`, Haar measure on `M_Q(𝔸)`, coordinates `e`, weight
`β`, parameters `x`, `x'` and truncation parameter `T`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §5.2, printed p.320 (PDF p.329), and
§7, printed p.324 (PDF p.333). There Lapid uses the regularized inner product on the norm-one
Levi component `M_Q`, defined as the value of the meromorphic continuation of the convergent
integral. Lapid credits H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*,
J. Amer. Math. Soc. 12 (1999), §12, printed pp.207–208, whose regularized inner product in
equation (48) uses a `K`-averaged Levi pairing. The reduction applies abstract continuation
lemmas to the weighted integral given common convergence.

## Proof

Both propositions provide a threshold `c₀` for the truncation parameter, chosen after the group
data and before the standard parabolic and `T`. The proof takes the threshold `c₀` of the
hypothesis as the threshold of the conclusion. After the remaining binders are introduced, each
clause is one theorem of the module
`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic` (namespace
`Langlands.Global.ArthurTruncation`). Those theorems take the inclusion `Δ_0^Q ⊆ Δ_0`, which is
the membership of `S` in the powerset of the simple roots (`Finset.mem_powerset`). They also ask
for an s-finite measure `μM`; instance search supplies it, since a Haar measure on the σ-compact
group `M_Q(𝔸)` is σ-finite.

- Clause 1 (uniqueness of the value): `regularizedLeviTruncatedInnerProduct_eq`.
- Clause 2 (the set of points with a value is open in linear coordinates, and the regularized
  value is holomorphic on it): `isOpen_preimage_setOf_hasRegularizedLeviTruncatedInnerProduct`
  and `isHolomorphicInCoordinatesOn_regularizedLeviTruncatedInnerProduct`.
- Clause 3 (the value of the convergent integral):
  `hasRegularizedLeviTruncatedInnerProduct_of_convergent`.
- Clause 4 (sesquilinearity, for `T` beyond `c₀`): the hypothesis, applied to `T` and to the
  two families `φs`, `ψs`, gives a nonempty set `W`, open in linear coordinates, on which all
  the pairs `(φs a, ψs b)` converge.
  `hasRegularizedLeviTruncatedInnerProduct_linearCombination_of_isAutomorphicOn` then gives the
  value of the continuation for the two linear combinations at `ω₀`.

Clauses 1–3 do not use the hypothesis. The theorems need the instance `IsAffine G.X.left`, which
the proof supplies as `isAffine_of_isAffineHom G.X.hom`, as the statement does.
