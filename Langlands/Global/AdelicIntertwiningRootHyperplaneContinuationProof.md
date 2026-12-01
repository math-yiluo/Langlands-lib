# Root-hyperplane continuation of intertwining operators

`Langlands.Global.intertwiningRootHyperplaneContinuation` proves
`Langlands.Global.IntertwiningRootHyperplaneContinuationStatement.{u}` (module
`Langlands.Global.AdelicRootHyperplaneContinuationStatement`) with all its binders,
hypotheses and its universe.

For number-field parabolics `P = MU` (presentation `r`) and `Q = M'V`, a rational Weyl
representative `(w, c)`, a retraction `π' : Q → M'`, a maximal compact `K` with
`P(𝔸)K = Q(𝔸)K = G(𝔸)` and an automorphic form `φ ∈ 𝒜_P`, it gives

- finitely many functions `ψ i` on `G(𝔸)` and scalar coefficients `coeff i` on
  `X^*(P) ⊗ ℂ`, meromorphic in linear coordinates with one domain `D`;
- a bound `R` such that
  `hK.intertwiningOperator hK' iU l iV c π' w φ λ g = ∑ i, coeff i λ * ψ i g`
  for every `g` and every `R`-regular `λ`;
- for every linear coordinate system `e : ℂⁿ ≃ X^*(P) ⊗ ℂ` and every `s₀ ∈ ℂⁿ`, a finite
  set `S` of roots of `A` in the unipotent radical of `P`, an exponent `m` and an open
  neighborhood `W` of `s₀` such that for every `g` the function
  `s ↦ (∏ β ∈ S, rootFunctional β (e s - e s₀))^m * ∑ i, coeff i (e s) * ψ i g`
  agrees on `W ∩ e⁻¹(D)` with a function complex differentiable on `W`.

The roots, the exponent and the neighborhood do not depend on `g`.

## Lean proof

The proof is one application:
`intertwiningRootFactorizationReduction intertwiningRootFactorization`.

- `Langlands.Global.intertwiningRootFactorization` (module
  `Langlands.Global.AdelicIntertwiningRootFactorizationProof`) proves
  `IntertwiningRootFactorizationStatement.{u}`. It gives, in the same setting, the
  functions `ψ i`, the coefficients `coeff i` with domain `D` and the agreement on a
  regular region. On `D` each coefficient is a finite sum of products of factors. Each
  factor is entire in every linear coordinate system, or is meromorphic with domain `D`
  and invariant under translations within `D` by the kernel of the root form of one
  root of `A` in the unipotent radical of `P`.
- `Langlands.Global.intertwiningRootFactorizationReduction` (module
  `Langlands.Global.AdelicIntertwiningRootFactorizationReduction`) proves
  `IntertwiningRootFactorizationReductionStatement.{u}`, the implication from
  `IntertwiningRootFactorizationStatement.{u}` to
  `IntertwiningRootHyperplaneContinuationStatement.{u}`. It keeps `ψ`, `coeff`, `D` and
  the regular region. An entire factor has root-hyperplane poles with no roots
  (`hasRootHyperplanePoles_of_differentiable`). An invariant factor has poles only
  along the hyperplane of its root, by the one-variable criterion
  `hasRootHyperplanePoles_of_kernel_invariant`. Finite sums and products keep this
  property, and `exists_rootPoleData_sum_mul` chooses one root set, exponent and
  neighborhood for every point `g`.

These lemmas are in `Langlands.Analysis.Meromorphic.RootHyperplanePoles`. The module adds
no other argument.

## Sources

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024):

- Theorem 2.3, p. 191: (3) `M(w, λ)` admits a meromorphic continuation; (6) the
  singularities of `M(w, λ)φ` are along root hyperplanes.
- §8.6, pp. 225–226, proof of (6): for an elementary symmetry the operator depends on
  `λ` only through one coroot coordinate, and a general `M(w, λ)` is a product of such
  operators.

Only the number field case is proved. The proof of the root factorization and its own
sources are described in `AdelicIntertwiningRootFactorizationProof.md`.
