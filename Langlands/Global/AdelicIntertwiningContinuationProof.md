# Meromorphic continuation of global intertwining operators

Module `Langlands.Global.AdelicIntertwiningContinuationProof`. Its single declaration,
`Langlands.Global.intertwiningMeromorphicContinuation`, proves the Library statement
`Langlands.Global.IntertwiningMeromorphicContinuationStatement.{u}` (module
`Langlands.Global.AdelicIntertwiningContinuationStatement`) at an arbitrary universe level `u`,
without hypotheses. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Statement proved

`IntertwiningMeromorphicContinuationStatement` is Bernstein–Lapid, Theorem 2.3 (3), in the number
field case. Take a number field `F`, a connected reductive `G`, a parabolic `P = MU` of `G` with
presentation `r`, a parabolic `Q = M'V` of `G` (a closed immersion `q`) with a retraction
`π' : Q → M'` of its Levi `l'`, a pair `(w, c)` with `IsWeylConjugation p l q l' w c`, a maximal
compact `K` with `hK : IsIwasawaCompact p K` and `hK' : IsIwasawaCompact q K`, a closed matrix
embedding `rho`, and an automorphic form `φ` on `U(𝔸)M(F) \ G(𝔸)`. Then there are

- a natural number `k` and functions `ψ i : G(𝔸) → ℂ` (`i : Fin k`), each an automorphic form on
  `V(𝔸)M'(F) \ G(𝔸)` (`IsAutomorphicFunctionOn` for `parabolicQuotientSubgroup F q iV l'` and
  `K.comap (ofInfinite F G)`),
- scalar functions `coeff i` on `X^*(P) ⊗ ℂ` (`ComplexCharacterParameter F P`) and a set `D`
  with `IsMeromorphicInCoordinatesOn (coeff i) D` for every `i`, and
- a real number `R₀`,

such that `hK.intertwiningOperator hK' iU l iV c π' w φ λ g = ∑ i, coeff i λ * ψ i g` for every
`g ∈ G(𝔸)` and every `λ` with `r.IsRegularParameter hA hT R₀ λ`. Here
`hK.intertwiningOperator hK' iU l iV c π' w φ λ` is the Library form of `M(w, λ)φ` (module
`Langlands.Global.AdelicIntertwiningOperator`), and `IsMeromorphicInCoordinatesOn f D` (module
`Langlands.Analysis.Meromorphic.LinearCoordinates`) means that the parameter space is
finite-dimensional and that `f ∘ e` is meromorphic on `ℂⁿ` with domain of holomorphy `e ⁻¹' D`
for every complex linear isomorphism `e : ℂⁿ ≃ X^*(P) ⊗ ℂ`. The page of the module
`Langlands.Global.AdelicIntertwiningContinuationStatement` explains the statement and its
relation to the source: the reduction of a nonstandard `Q`, the role of `π'` and `hK'`, and the
region of regular parameters.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), 187–234, registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein` (the publication folder, with the
arXiv TeX source `1911.02342.tex`) and, for the journal PDF alone, as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`. Page numbers are journal
pages.

- Theorem 2.3 (3), p. 191 (TeX lines 458–460): "For any `w ∈ W(P, Q)`, the map
  `λ ↦ M(w, λ)φ`, taking values in a finite-dimensional linear subspace of `𝒜_Q`, admits a
  meromorphic continuation to `𝔛_P`."
- §8.2, the Lemma, p. 222 (TeX lines 3274–3290): "For any `φ ∈ 𝒜_P` and `w ∈ W(P, Q)` the
  automorphic forms `M(w, λ)φ`, whenever defined, belong to a finite-dimensional linear subspace
  of `𝒜_Q` (independently of `λ`)."
- §8.5, *Meromorphic continuation of intertwining operators*, pp. 224–225: the deduction of the
  continuation of `M(w, λ)φ` from that of the Eisenstein series, ending with the formula
  `M(w, λ)φ = D̃(λ)⁻¹ (D(λ)((C_{G,Q} E(φ, λ))_{-wλ}))`.

The source states the finite dimensionality and the continuation together. The proof below
combines them as the source's Theorem 2.3 (3) does: the Lemma of §8.2 gives the
finite-dimensional space, and §8.5 gives the continuation.

## Proof

The proof is a term that applies three Library theorems; it contains no other argument. All
names are in the namespace `Langlands.Global`.

1. `intertwiningMeromorphicContinuationReduction` (module
   `Langlands.Global.AdelicIntertwiningContinuationReduction`) proves
   `IntertwiningMeromorphicContinuationReductionStatement.{u}`, which is by definition the
   implication

   ```lean
   IntertwiningFiniteSpanStatement.{u} → IntertwiningWeakMeromorphicContinuationStatement.{u} →
     IntertwiningMeromorphicContinuationStatement.{u}
   ```

   Its proof takes the larger of the two regularity thresholds. On the parameters regular for
   that threshold, the meromorphic family of the second premise equals `M(w, λ)φ`, which lies
   in the span of the finitely many automorphic forms of the first premise.
   `Langlands.Analysis.Meromorphic.exists_meromorphic_expansion_of_mem_span` (module
   `Langlands.Analysis.Meromorphic.FiniteDimensionalValues`) then passes to a linearly
   independent subfamily of these forms and writes the coefficients as continuous linear
   functionals of the family. These functionals evaluate at finitely many points of `G(𝔸)` and
   apply a linear left inverse to the evaluation matrix of the independent forms. Each
   coefficient is therefore meromorphic in linear coordinates on the same domain of holomorphy.
2. `intertwiningFiniteSpan` (module `Langlands.Global.AdelicIntertwiningFiniteSpanProof`) proves
   `IntertwiningFiniteSpanStatement.{u}`: for regular `λ`, `M(w, λ)φ` lies in the complex span
   of finitely many automorphic forms on `V(𝔸)M'(F) \ G(𝔸)`. This is the regular-parameter case
   of the Lemma of §8.2.
3. `intertwiningWeakMeromorphicContinuation` (module
   `Langlands.Global.AdelicIntertwiningWeakContinuationProof`) proves
   `IntertwiningWeakMeromorphicContinuationStatement.{u}`: `λ ↦ M(w, λ)φ` agrees, for regular
   `λ`, with a function that is meromorphic in linear coordinates with values in the functions
   on `G(𝔸)`, with the topology of pointwise convergence. This is the continuation of §8.5.

The application `intertwiningMeromorphicContinuationReduction intertwiningFiniteSpan
intertwiningWeakMeromorphicContinuation` proves `IntertwiningMeromorphicContinuationStatement.{u}`.
The pages of the three modules named above describe the proofs of their theorems and where they
differ from the source.

See the [statement](AdelicIntertwiningContinuationStatement.md), [finite-span proof](AdelicIntertwiningFiniteSpanProof.md), [weak continuation proof](AdelicIntertwiningWeakContinuationProof.md) and [reduction](AdelicIntertwiningContinuationReduction.md).
