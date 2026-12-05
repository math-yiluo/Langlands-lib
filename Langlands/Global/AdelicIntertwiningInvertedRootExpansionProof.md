# Inverted-root expansion of intertwining operators (proof)

Module `Langlands.Global.AdelicIntertwiningInvertedRootExpansionProof`.

`Langlands.Global.intertwiningInvertedRootExpansion` proves
`Langlands.Global.IntertwiningInvertedRootExpansionStatement.{u}` (module
`Langlands.Global.AdelicIntertwiningInvertedRootExpansionStatement`) at an arbitrary universe
`u`, with no hypotheses. Lean reports the axioms `propext`, `Classical.choice` and
`Quot.sound`.

For a standard parabolic family `𝓕` of a group over a number field, a maximal compact `K` in
good position, a closed matrix embedding `rho`, standard indices `I'`, `J`, a rational point `n`
normalizing the maximal split torus with `c : M_J → M_{I'}` such that `(n, c)` presents an
element of `W(P_{I'}, P_J)`, a retraction `π` of the Levi of `P_J`, and `φ'` automorphic on
`U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`, the statement gives finitely many automorphic forms `Φ i` on
`U_J(𝔸) M_J(F) \ G(𝔸)` and coefficients `coeff i` on `X^*(P_{I'}) ⊗ ℂ`, meromorphic in linear
coordinates on one domain `D` and with poles along the hyperplanes of the root forms of the
roots of `A_{I'}` in `U_{I'}` inverted by `n`, such that `M(n, μ) φ' (g) = ∑ i, coeff i μ * Φ i g`
for every `g` when `Re μ` is sufficiently regular. The exact hypotheses are in the Markdown of
the statement module.

[Statement](AdelicIntertwiningInvertedRootExpansionStatement.md)

## Proof

The proof is a term that applies one Library implication to two Library theorems; it contains
no other argument. All names are in the namespace `Langlands.Global`.

`intertwiningInvertedRootExpansion_of_inputs` (module
`Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly`) proves
`IntertwiningInvertedRootExpansionAssemblyStatement.{u}`, the implication
`IntertwiningMeromorphicContinuationStatement.{u} → IntertwiningCocycleStatement.{u} →
IntertwiningInvertedRootExpansionStatement.{u}`. Its two hypotheses are supplied by:

1. `intertwiningMeromorphicContinuation` (module
   `Langlands.Global.AdelicIntertwiningContinuationProof`), which proves
   `IntertwiningMeromorphicContinuationStatement.{u}`: on the region of regular parameters,
   `M(w, λ)φ` agrees with a finite sum `∑ i, coeff i λ * ψ i` of automorphic forms for the
   target parabolic with coefficients meromorphic in linear coordinates (Bernstein–Lapid,
   Theorem 2.3 (3)).
   [Continuation of intertwining operators](AdelicIntertwiningContinuationProof.md)
2. `intertwiningCocycle` (module `Langlands.Global.AdelicIntertwiningCocycleProof`), which
   proves `IntertwiningCocycleStatement.{u}`: for finite expansions of `M(w, λ)φ`, of each
   `M(w', μ)(ψ i)` and of `M(w' w, λ)φ`, the relation `M(w' w, λ) = M(w', wλ) ∘ M(w, λ)` holds on
   the common domain (Bernstein–Lapid, Theorem 2.3 (5)).
   [Cocycle relation](AdelicIntertwiningCocycleProof.md)

The page of the assembly module describes the proof of the implication: the Weyl element of `n`
is decomposed into elementary steps whose roots pull back to roots inverted by `n`
(`intertwiningInvertedElementaryChain`), the continued expansions of the steps are composed by
the cocycle relation along the chain, and the coefficients of each step, invariant under the
kernel of one root form, have poles only along the hyperplanes of the corresponding inverted
roots.
[Assembly](AdelicIntertwiningInvertedRootExpansionAssembly.md)

## Provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
Theorem 2.3 (3) and (6), p. 191, and its proof in §8.6, pp. 225–226, which decomposes `w` into
elementary symmetries and uses the multiplicativity of intertwining operators to show that the
singularities of `M(w, λ)` lie along hyperplanes `⟨λ, β^∨⟩ = c` with `β ∈ Φ_P` and `wβ < 0`.
Only the number field case is proved.
