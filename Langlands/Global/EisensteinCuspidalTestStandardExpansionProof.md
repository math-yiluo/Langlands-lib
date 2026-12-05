# Continued cuspidal-test expansions for standard parabolics (proof)

Module `Langlands.Global.EisensteinCuspidalTestStandardExpansionProof`.

`Langlands.Global.eisensteinCuspidalTestStandardExpansion` proves
`Langlands.Global.EisensteinCuspidalTestStandardExpansionStatement.{u}` (module
`Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningReduction`) at an arbitrary universe
`u`, with no hypotheses. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Statement](AdelicEisensteinCuspidalTestIntertwiningReduction.md)

## What is proved

The setting is a standard parabolic family `𝓕` of a connected reductive group `G` over a number
field `F`, a maximal compact subgroup `K` of `G(𝔸)` in good position for `𝓕`, a closed matrix
embedding and a smoothness datum. For every standard index `I`, every `φ` automorphic on
`U_I(𝔸) M_I(F) \ G(𝔸)` and every standard index `J` there are finitely many functions `Φ i` on
`G(𝔸)`, complex linear maps `L i : X^*(P_I) ⊗ ℂ → X^*(P_J) ⊗ ℂ`, scalar functions `c i` on
`X^*(P_I) ⊗ ℂ` and a set `D` such that

1. every `c i` is meromorphic in linear coordinates with domain `D`;
2. every `c i` has poles along the hyperplanes of the root forms of the roots of `A_I` in `U_I`
   (`HasRootHyperplanePoles` with `(𝓕.rootPresentation I).unipotentRoots`);
3. for some `R`, every `R`-regular parameter `λ` of `P_I`, every cusp form `ψ` on
   `M_J(F) \ M_J(𝔸)` and every `g ∈ G(𝔸)`, the norm-one Levi test along `P_J` of the
   Eisenstein series `E(φ, λ)` equals `∑ i, c i λ` times the same test of the twist of `Φ i` by
   `L i λ` with the Iwasawa height of `P_J`.

The exact binders and the meaning of each notion are in the Markdown of the statement module.

## Proof

The proof is a term that applies one Library reduction to two Library theorems. All three names
are in the namespace `Langlands.Global`.

```
eisensteinCuspidalTestStandardExpansionReduction eisensteinCuspidalTestIntertwiningExpansion
  intertwiningRestrictedCuspidalTestContinuation
```

1. **The reduction.** `eisensteinCuspidalTestStandardExpansionReduction` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningReduction`) proves
   `EisensteinCuspidalTestStandardExpansionReductionStatement.{u}`, the implication
   `EisensteinCuspidalTestIntertwiningExpansionStatement.{u} →
   IntertwiningRestrictedCuspidalTestContinuationStatement.{u} →
   EisensteinCuspidalTestStandardExpansionStatement.{u}`. From the tested constant-term formula
   it takes, for given `I`, `φ` and `J`, finitely many terms `t` with a standard index `I' t`
   contained in `I`, a Weyl representative `n t` positive on `I`, the data `c t`, `π t` and an
   automorphic `φ' t`, and a bound `R₀`. It applies the restricted continuation to each term and
   obtains functions `Φ t j`, coefficients `coeff t j` with domain `D t` and bounds `R t`. The
   terms of the conclusion are indexed by an enumeration of `Σ t, Fin (m t)`. The term `(t, j)`
   carries the function `Φ t j`, the linear map
   `weylParameter (𝓕.l (I' t)) (c t) (π t) ∘ₗ parameterRestrict (f t)` and the coefficient
   `coeff t j`. The common domain is the finite intersection of the `D t`, and the bound is
   `max R₀ 0 + ∑ t, |R t|`. The Markdown of that module describes the steps.
   [Reduction](AdelicEisensteinCuspidalTestIntertwiningReduction.md)

2. **The tested constant-term formula.** `eisensteinCuspidalTestIntertwiningExpansion` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof`) proves the first
   premise `EisensteinCuspidalTestIntertwiningExpansionStatement.{u}` without hypotheses. In
   the range of convergence, the test along `P_J` of `E(φ, λ)` is the sum of the tests of the
   intertwining terms `[M(n t, λ|) φ' t]` over the Weyl elements with target `P_J` that are
   positive on the simple roots in `I`.
   [Tested constant-term formula](AdelicEisensteinCuspidalTestIntertwiningExpansionProof.md)

3. **The restricted continuation.** `intertwiningRestrictedCuspidalTestContinuation` (module
   `Langlands.Global.AdelicIntertwiningRestrictedCuspidalTestContinuationProof`) proves the
   second premise `IntertwiningRestrictedCuspidalTestContinuationStatement.{u}` without
   hypotheses. The tests of each intertwining term at the restricted parameters `λ|`,
   `λ ∈ X^*(P_I) ⊗ ℂ`, are finite sums with coefficients meromorphic in `λ`, with poles along
   the root hyperplanes of `P_I`.
   [Restricted continuation](AdelicIntertwiningRestrictedCuspidalTestContinuationProof.md)

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234 (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`;
  TeX `1911.02342.tex`). §6.10, Lemma with (6.17) and (6.18), p. 208: the cuspidal part of the
  constant term of `E(φ, λ)` as a sum of intertwining terms. Theorem 2.3 (3), p. 191, and §8.6,
  pp. 225–226: the meromorphic continuation of `M(w, λ)` and the location of its singularities
  on root hyperplanes; §8.6 concludes from (6.18) that the singularities of `E(φ, λ)` lie on root
  hyperplanes.

The statement proved here is the consequence of these results for the cusp-form tests of the
constant term along a standard `P_J`. The Markdown of the statement module explains how each
premise is derived from the sources.
