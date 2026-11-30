# Cocycle relation of intertwining operators (proof)

Module `Langlands.Global.AdelicIntertwiningCocycleProof`.

`Langlands.Global.intertwiningCocycle` proves `Langlands.Global.IntertwiningCocycleStatement.{u}`
at an arbitrary universe `u`, with no hypotheses. Lean reports the axioms `propext`,
`Classical.choice` and `Quot.sound`.

For parabolics `P = MU`, `Q = M'V` and `Q'' = M''V''` of a connected reductive group over a
number field, Weyl conjugations `(w, c)` from `P` to `Q` and `(w', c')` from `Q` to `Q''`, a
maximal compact `K` with `P(𝔸)K = Q(𝔸)K = Q''(𝔸)K = G(𝔸)`, `φ ∈ 𝒜_P`, and given finite
expansions with meromorphic coefficients

- `M(w, λ)φ = ∑ i, coeff i λ · ψ i` (domain `D`),
- `M(w', μ)(ψ i) = ∑ j, coeff' i j μ · χ j` (domain `D'`, for each `i`),
- `M(w' w, λ)φ = ∑ j, coeff'' j λ · χ'' j` (domain `D''`),

each valid for sufficiently regular parameters, the statement says that

`∑ j, coeff'' j λ * χ'' j g = ∑ i, coeff i λ * ∑ j, coeff' i j (wλ) * χ j g`

for every `λ ∈ D ∩ D''` with `wλ ∈ D'` and every `g ∈ G(𝔸)`, where `wλ` is
`weylParameter l c π' λ`. The exact hypotheses are in the Markdown of the statement module.

[Statement](AdelicIntertwiningCocycleStatement.md)

## Proof

The proof is a term that applies one Library reduction to four Library theorems; it contains
no other argument. All names are in the namespace `Langlands.Global`.

`intertwiningCocycle_of_inputs` (module `Langlands.Global.AdelicIntertwiningCocycleReduction`)
proves `IntertwiningCocycleStatement.{u}` from four hypotheses. They are supplied by:

1. (FE) `eisensteinFunctionalEquation` (module
   `Langlands.Global.AdelicEisensteinFunctionalEquationProof`), which proves
   `EisensteinFunctionalEquationStatement.{u}`, the functional equation
   `E(M(w, λ)φ, wλ) = E(φ, λ)` of the continued Eisenstein series.
   [Functional equation](AdelicEisensteinFunctionalEquationProof.md)
2. (IC) `intertwiningMeromorphicContinuation` (module
   `Langlands.Global.AdelicIntertwiningContinuationProof`), which proves
   `IntertwiningMeromorphicContinuationStatement.{u}`, the finite expansion of `M(w, λ)φ` in
   automorphic forms with meromorphic coefficients.
   [Continuation of intertwining operators](AdelicIntertwiningContinuationProof.md)
3. (PC) `eisensteinPointwiseContinuation` (module
   `Langlands.Global.AdelicEisensteinPointwiseContinuationProof`), which proves
   `EisensteinPointwiseContinuationStatement.{u}`, the pointwise meromorphic continuation of
   Eisenstein series for finite families with one common domain.
   [Pointwise continuation](AdelicEisensteinPointwiseContinuationProof.md)
4. (GI) `eisensteinGenericInjectivity` (module
   `Langlands.Global.AdelicEisensteinGenericInjectivityProof`), which proves
   `EisensteinGenericInjectivityStatement.{u}`, the injectivity of `φ ↦ E(φ, λ)` on finite
   families of automorphic forms for `λ` in an open dense set of each chart.
   [Generic injectivity](AdelicEisensteinGenericInjectivityProof.md)

The page of the reduction describes its proof: it builds automorphic expansions of
`M(w' w, λ)φ` and of each `M(w', μ)(ψ i)` with (IC), applies (FE) three times to the
continuations given by (PC), obtains by (GI) the relation between the two automorphic
expansions on an open dense set, and transfers it to the given expansions by meromorphic
uniqueness.
[Reduction](AdelicIntertwiningCocycleReduction.md)

## Provenance

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`: Theorem 2.3 (5), p.191, for
`w ∈ W(P, Q)` and `w' ∈ W(Q, Q')`, `M(w'w, λ) = M(w', wλ) ∘ M(w, λ)`; its proof in §8.6,
p.225, from the functional equation (Theorem 2.3 (4)) and the injectivity (8.4). No condition
on the lengths of `w`, `w'` and `w'w` is imposed. Only the number field case is proved.
