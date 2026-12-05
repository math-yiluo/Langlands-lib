# Eisenstein continuation with root-hyperplane poles for a compact subgroup in good position

Module `Langlands.Global.EisensteinGoodPositionRootHyperplaneContinuationProof`
contains one theorem:

- `Langlands.Global.eisensteinGoodPositionRootHyperplaneContinuation`, which proves
  `Langlands.Global.EisensteinGoodPositionRootHyperplaneContinuationStatement`
  (module `Langlands.Global.AdelicEisensteinGoodPositionRootHyperplaneReduction`) at
  its universe parameter `u`, with no hypotheses.

## Statement proved

The statement concerns a number field `F`, a connected reductive group `G` over `F`, a
parabolic `p : P → G` with Levi `M`, unipotent radical `U` and root presentation `r`
relative to a split torus `A` of `M`, and a standard parabolic family `𝓕` of `G`. It also
fixes a maximal compact subgroup `K` of `G(𝔸)` with `P(𝔸) K = G(𝔸)`
(`IsIwasawaCompact p K`). It assumes that `K` is in good position with respect to `𝓕`:

- `P₀(𝔸) K = G(𝔸)` for the minimal standard parabolic `P₀` of `𝓕`;
- for every standard index `J`, the inverse image of `K` in `M_J(𝔸)` is a maximal
  compact subgroup of `M_J(𝔸)`.

Let `φ` be an automorphic function on `U(𝔸) M(F) \ G(𝔸)` (`IsAutomorphicFunctionOn` for
the subgroup `parabolicQuotientSubgroup`). The statement concludes that the Eisenstein
series `E(φ, λ)` (`hK.eisensteinSeries φ λ`) has one pointwise meromorphic continuation
`EP` with one domain `DP`. This continuation equals the series for `Re λ` sufficiently
regular. Near every point `λ₀`, in every linear coordinate system, the following data
serve every `g ∈ G(𝔸)`:

- a finite set `S ⊆ r.unipotentRoots` of roots of `A` in the unipotent radical;
- an exponent `m`;
- an open neighbourhood `W`.

On `W`, wherever `λ ∈ DP`, the function `(∏ β ∈ S, B(λ - λ₀, β))^m · EP(λ)(g)` agrees with a
function holomorphic on `W`. Here `B(·, β)` is the linear form `r.rootFunctional hA hT β`
attached to `β`.

## Proof

The proof is the single term

```lean
eisensteinGoodPositionRootHyperplaneReduction eisensteinMeromorphicContinuation
  leadingCuspidalInjectivity leviCuspFormPairingMajorant eisensteinCuspidalTestRootHyperplane
```

It applies the reduction `eisensteinGoodPositionRootHyperplaneReduction` (module
`Langlands.Global.AdelicEisensteinGoodPositionRootHyperplaneReduction`), which proves
the implication `EisensteinGoodPositionRootHyperplaneReductionStatement`, to the four
premises of that implication. Each premise is a statement in universe `u` proved in the
Library without hypotheses:

| Premise | Theorem | Module |
|---|---|---|
| `EisensteinMeromorphicContinuationStatement` | `eisensteinMeromorphicContinuation` | `Langlands.Global.AdelicEisensteinContinuationProof` |
| `LeadingCuspidalInjectivityStatement` | `leadingCuspidalInjectivity` | `Langlands.Global.AdelicLeadingCuspidalInjectivityProof` |
| `LeviCuspFormPairingMajorantStatement` | `leviCuspFormPairingMajorant` | `Langlands.Global.AdelicLeviCuspFormMajorantProof` |
| `EisensteinCuspidalTestRootHyperplaneStatement` | `eisensteinCuspidalTestRootHyperplane` | `Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneProof` |

All names are in the namespace `Langlands.Global`. The premises provide:

- the continuation of `E(φ, λ)` as a meromorphic function into the Fréchet spaces of
  smooth functions of uniform moderate growth, whose values are automorphic forms on the
  domains of its local presentations;
- the injectivity of leading cuspidal components (Bernstein–Lapid, Theorem 6.3);
- weighted majorants of cusp forms on the standard Levi subgroups;
- the meromorphic continuation of the norm-one Levi pairings of the standard constant
  terms of `E(φ, λ)` with cusp forms, where near each point one product of root forms
  clears all of them.

The reduction detects the poles of the continuation through these cuspidal tests. The
injectivity, the majorants and the good-position hypotheses transfer the root-hyperplane
clearing of the tests to every point evaluation of the continuation. The Markdown page of
`Langlands.Global.AdelicEisensteinGoodPositionRootHyperplaneReduction` describes this
argument.

## Provenance

The statement is the main theorem of J. Bernstein and E. Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), 187–234 (registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`), in its number-field form:
Theorem 2.3 (1) and (6), p. 191, together with the Corollary of §8.6, pp. 225–226, which
gives one product of root forms `⟨λ - λ₀, β^∨⟩` clearing the singularities near `λ₀`. The
paper fixes a maximal compact subgroup of `G(𝔸)` in good position (§2.1, p. 190, citing
Mœglin–Waldspurger I.1.4): `G(𝔸) = M(𝔸) U(𝔸) K` and `M(𝔸) ∩ K` is maximal compact in
`M(𝔸)` for every standard parabolic. The two good-position hypotheses of the Lean
statement are these conditions. The pole-detection step follows §8.6: the singularities of
`E(φ, λ)` are those of its cuspidal components (Mœglin–Waldspurger I.4.10), and by (6.18)
these lie along root hyperplanes.
