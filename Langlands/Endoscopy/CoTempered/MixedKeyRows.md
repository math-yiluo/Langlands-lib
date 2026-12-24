# Rows of the positive key changes and of the factor inputs

The module `Langlands.Endoscopy.CoTempered.MixedKeyRows` packages the GL rows of a
change of positive key in AGIKMS §7.6 case (c): the representation `π_ψ` of a family
`X` of A-parameters of the Weil group of `E` and the representation `π_ψ̂` of the
swapped family, each with Arthur's action, read as the GL rows of two keys `a` and
`b`, together with a terminal sign `β` of the actual Aubert complex of the first on
the second. From one such pair it builds both the key change
`MixedComparisonKeys.KeyChange` that the comparison statements of
`MixedComparisonPair` take at every `s`, and the factor input
`MixedSplitInput.FactorInput` that `MixedBranch.Factors` asks for, so that the two
carry the same sign. It also shows that these rows depend on the family only through
its total character. All constructions and lemmas of the namespace `MixedKeyRows`
have complete proofs. The module states `HattedTraceStatement` and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv 2410.13504 (cited as AGIKMS). In the
proof of AGIKMS Proposition 4.5.2 and Corollary 4.5.3 the sign `β(ψ)` is the terminal
sign of the Aubert complex of `π_ψ` with Arthur's action on `π_ψ̂`; it depends only on
the representation `π_ψ` of `GL_N(E)`, that is, on the A-parameter `ψ = ⊕ X j` up to
equivalence, and not on a decomposition of `ψ` into members. Lemma 7.6.2 and the
induction step (c) of §7.6 use this sign at the change of the positive key. The
statements `whole` and `plus` of `MixedBranch.Factors` ask for a factor input for
every hatted family `Y` (`MixedMarkedSplit.Hatted`), each indexed by its own members;
the reindexing of this module lets one pair of rows, built once for one family, serve
all of them.

## Contents

### Degree casts

`castSpace h V` reads a representation space of `GL_N(E)` (`MixedSign.Space`) at a
degree `N'` equal to `N` along `h : N = N'`. `castEquiv`, `castEquiv_twists`,
`castSpace_finite`, `castSpace_irreducible`, `castNormalized`, `castRow` and
`castTerminal` carry an operator, its twisting by the pinned twist of `σ`, finite
length, irreducibility, Arthur's normalization `MixedOperators.ArthurNormalized`, a GL
row `MixedOperators.Row`, and a terminal sign `MixedOperators.TerminalSign` of the
actual Aubert complex `MixedOperators.sourceComplex` along the same cast. The terminal
sign `β` itself is unchanged.

### Total characters

- `SameTrace X X'`: for families `X : ∀ j : Fin n, ARep (W_E) (d j)` and
  `X' : ∀ j : Fin n', ARep (W_E) (d' j)` of A-parameters, the sums of the traces of
  the members agree at every point `((w, b), c)` of `W_E × SL₂ × SL₂`.
- `SameTrace.degree`: such families have the same total degree `∑ d j = ∑ d' j`
  (evaluate at the identity).
- `SameTrace.swap`: the swapped families (`swapRep`, exchanging the two `SL₂`
  factors) have the same total character.
- `SameTrace.associated`: the associated L-parameters (`associatedArtinRep`) have
  the same total character on `W_E × SL₂`.
- `SameTrace.castSucc`: removing the last members, when those agree (equal degrees and
  `HEq` members), leaves families with the same total character.

### Parameters

- `ParameterAt c N S rep pos`: there is an L-parameter `φ` of `W_E` of degree `N`
  whose trace is `S`, and an automorphic object `A` of `GL_N(E)` whose class is the
  image of the class of `φ` under the correspondence `c` (normalized by
  `GLNormalization`), with `A` equivalent to `rep`.
- `hasParameter_iff`: `MixedOperators.HasParameter c X rep pos` is `ParameterAt` at the
  total degree of `X` and the total character of the associated L-parameter of `X`.
  The condition depends on `X` only through this character.
- `ParameterAt.cast`: `ParameterAt` is carried along a degree equality and a pointwise
  equal character.

### Reindexing and row pairs

- `reindex h src`: an Arthur row `MixedOperators.ArthurRow` of `X` is an Arthur row
  of every `X'` with `SameTrace X X'`: the same representation with the same action,
  read at the equal degree.
- `RowPair σ hσ hc ψW c X D a b`: the Arthur rows `src` of `X` and `tgt` of the
  swapped family, the degree equality `∑ d j = b.G.degree`, the GL rows `srcRow` of
  `src` at `a` and `tgtRow` of `tgt` at `b` (for the transfers `D`), a sign `β`, and
  the terminal sign `β` of the actual Aubert complex of `src` on `tgt`. These are the
  fields of `MixedSplitInput.FactorInput` that do not involve a factor comparison.
- `RowPair.ofOrdinary`: the row pair whose sign is
  `MixedSplitInput.FactorInput.ordinaryBeta`, the terminal sign that
  `MixedOrdinarySwapStatement` supplies when one block of `X` has the shape `φ₀ ⊠ S₂`
  and the others are tempered.
- `RowPair.reindex P h` and `RowPair.reindex_β`: a row pair of `X` is a row pair of
  every `X'` with `SameTrace X X'`, with the same sign `β`.
- `RowPair.keyChange`: the key change `KeyChange.ofTerminal` of the module
  `MixedKeyChange` for the rows and the terminal sign of a row pair, from the
  equality of the groups of `a` and `b`, principal orbital rows at both keys
  presenting the principal matching relations, the row changes along the inverse of
  `rowChange srcRow tgtRow`, and the Haar compatibility. Its sign is `P.β`.
- `RowPair.factorInput`: the factor input for a factor comparison `F₀` with
  `F₀.beta = P.β`, given ECR1 and the nonvanishing `MixedFactorSign.Nonvanishing` at
  `b`; its signed identity is `MixedFactorSign.signed_of_beta_eq`.

So a key change and a factor input built from the same row pair, or from its
reindexings, have the same sign.

## `HattedTraceStatement`

Let `X` be star case data with a star chain `C`, `R` a star case realization, `dual`
an involution of the indices fixing `C.ρ` and `X.block`, and `A` an A-parameter of
the Weil group of `E`. Any two hatted families `Y`, `Y'`
(`MixedMarkedSplit.Hatted X C R dual hρ hg`) in `MixedSplit.Family` for the lift of
the case data, `A` and the swapped GL part have the same total character:
`SameTrace Y.X Y'.X`.

Mathematically, each member of a hatted family is conjugate to the tensor block
`τ ⊠ S_a ⊠ S_b` of an L-representation `τ` trivial on `SL₂` whose Weil constituents
are the single catalog class of its label `(w, a, b)`, and the labels of the members
list the ambient blocks of the replacement; so the total character of a hatted family
is the sum over these labels of the character of `ρ_w ⊠ S_a ⊠ S_b`, which does not
depend on the family. A proof needs the trace of a tensor block, the equality of the
trace of a representation with the sum of the traces of its Jordan–Hölder
constituents, and the invariance of the trace under conjugation. This file states
the statement and does not prove it.

With `HattedTraceStatement`, the factor inputs of `MixedBranch.Factors.whole` for
all hatted families are `RowPair.factorInput` of `RowPair.reindex` of one row pair,
and those of `MixedBranch.Factors.plus` the same with `SameTrace.castSucc`.
