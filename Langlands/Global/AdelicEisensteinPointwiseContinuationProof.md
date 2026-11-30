# Pointwise meromorphic continuation of Eisenstein series for finite families

Module `Langlands.Global.AdelicEisensteinPointwiseContinuationProof`.

`Langlands.Global.eisensteinPointwiseContinuation` proves
`Langlands.Global.EisensteinPointwiseContinuationStatement.{u}` at an arbitrary universe
`u`, with no hypotheses. For a finite family `φ i` of automorphic forms on
`U(𝔸) M(F) \ G(𝔸)` and a closed matrix embedding of any size `N`, including `N = 0`, there
are functions `E i : X^*(P) ⊗ ℂ → (G(𝔸) → ℂ)` and one set `D` such that

- for every `i` and every `g`, the function `λ ↦ E i λ g` satisfies
  `IsMeromorphicInCoordinatesOn · D`;
- for some `R`, `E i λ = hK.eisensteinSeries (φ i) λ` for every `i` whenever
  `r.IsRegularParameter hA hT R λ`.

[Statement](AdelicEisensteinPointwiseContinuationStatement.md)

## Proof

The proof applies `eisensteinPointwiseFromFrechet` to `eisensteinMeromorphicContinuation`.

1. `eisensteinMeromorphicContinuation` proves `EisensteinMeromorphicContinuationStatement`,
   the continuation with values in the Fréchet spaces of functions of uniform moderate
   growth, for closed matrix embeddings of positive size.
   [Fréchet-valued continuation](AdelicEisensteinContinuationProof.md)
2. `eisensteinPointwiseFromFrechet` proves the implication
   `EisensteinMeromorphicContinuationStatement → EisensteinPointwiseContinuationStatement`.
   It replaces the given embedding by one of positive size, evaluates the local
   Fréchet-valued families at the points of `G(𝔸)` by continuous linear functionals, glues
   the resulting scalar meromorphic functions on one chart, and intersects the domains and
   bounds the agreement thresholds over the finite family.
   [Pointwise from Fréchet-valued](AdelicEisensteinPointwiseFromFrechet.md)

## Provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (1), p.191 (PDF
page 5); §3.1, p.192, for meromorphic functions with values in a locally convex space; the
Corollary at the end of §8.6, p.226 (PDF page 40). Point evaluations are continuous on the
Fréchet spaces of that Corollary, so the scalar functions `λ ↦ E(φ, λ)(g)` are meromorphic.
The common domain for a finite family is the intersection of the domains of its members.
