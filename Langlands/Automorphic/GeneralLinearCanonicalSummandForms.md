# Automorphic forms of an irreducible summand of canonical `L²([GL_n])`

Module `Langlands.Automorphic.GeneralLinearCanonicalSummandForms`, namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. `F` is a number field with compact adele
quotient. `H` is `L²([GL_{r+1}])` for the canonical measure, `π` its right action, and `Cusp` the
canonical full almost-everywhere cuspidal subspace. These are the conventions of
[the canonical cuspidal summand realization statement](GeneralLinearCanonicalCuspidalSummandRealizationStatement.md).

## Results

- `canonicalL2LocalAction_apply_localInclusion`: the canonical local right action
  `canonicalL2LocalAction F r p g` of a finite-place matrix `g` is `π` of the adelic point
  obtained by inserting `g` at the place `p`
  (`FiniteAdelicGL.localInclusion`, read through matrix coordinates). The proof identifies the two
  insertions by `GeneralLinearGroupPoints.adelicHomeomorph_ofPlace`.
- `exists_canonicalSummandFormRealization`: let `P` be an irreducible closed invariant subspace
  of `H` (`IsIrreducibleSubrepresentation`), cuspidal or not. Then there are an operator
  realization `R` of `GL_{r+1}` and a linear map `j : R.Space → H` such that
  1. `R ≠ ⊥` and `j` is injective;
  2. `j f ∈ P` and `j f` is the canonical class of `f` (`IsCanonicalGeneralLinearFormClass`) for
     every form `f` of `R`;
  3. `j` intertwines the finite local action `R.localRepresentation p` with
     `canonicalL2LocalAction F r p` at every finite place `p`;
  4. if `P` is not contained in `Cusp`, the only form of `R` that is cuspidal
     (`Langlands.Automorphic.IsCuspidal`) is `0`.

## Implemented proof

Choose the canonical split component and write `J` for the isometry `canonicalL2Equiv` from
`L²` of the positive-central quotient to `H`. It intertwines the right actions
(`canonicalL2Equiv_rightAction`). The inverse image `A` of `P` under `J` is closed and invariant,
its image is `P`, and it is nonzero. A closed invariant subspace of `A` has closed invariant
image in `P`, since `J` is a closed embedding, so irreducibility of `P` makes `A` minimal.

Take `R` to be `closedSubspaceRealization` of `A` and `j` to be `J` composed with
`closedSubspaceClassMap`, both from [`GeneralLinearClosedSubspaceForms`](GeneralLinearClosedSubspaceForms.md).
That module gives `R ≠ ⊥`, injectivity, membership in `A` and the class property. For the local
equation, `generalLinear_formClass_finiteRepresentation` compares the finite adelic action on
forms with right translation of classes. The first result above and right-equivariance of `J`
turn this into the local equation.

For the last item, a cuspidal form `f` of `R` has its class in the positive-quotient cuspidal
subspace (`mem_fullAEL2CuspidalSubmodule_of_isCuspidal`). Hence `j f ∈ Cusp` by
`mem_canonicalFullAEL2CuspidalSubmodule_iff`. Since `P ⊓ Cusp` is closed and invariant in `P`,
irreducibility makes it `0` or `P`. The second case means `P ≤ Cusp`, which is excluded.
Hence `j f = 0`, and `f = 0` by injectivity.

## Provenance

The existence of nonzero automorphic forms in a discrete automorphic representation is part of
Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.6.4, printed
p. 172 (PDF p. 186). The book's proof differs (see
[`GeneralLinearClosedSubspaceForms`](GeneralLinearClosedSubspaceForms.md)). The canonical quotient
follows (2.20), p. 68 (PDF p. 85). The retained source is
`getz-hahn-2024-automorphic-representations`.
