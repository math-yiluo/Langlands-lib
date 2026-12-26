# Proof of the tensor presentations for the smaller data of case (c)

The theorem `Langlands.Endoscopy.CoTempered.mixedModels` proves
`Langlands.Endoscopy.CoTempered.MixedModelsStatement` of
`Langlands.Endoscopy.CoTempered.MixedModels`, exactly as stated there. Under the premises
`SimConjCancelStatement`, `DirectSumLStatement`, `StarShapeStatement` and
`MixedStandardStatement`, and given the data of a one-block induction in case (c), it builds
the structure `MixedGamma.Models c.X C D'` whose ordinary blocks are `I.Δ` and whose mixed
block is `A`.

## Source

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets* (arXiv:2410.13504), §7.6, case (c), the proof of Lemma 7.6.2. The paper computes
the gamma factors of the smaller parameters `ψ₀'`, `φ_{π₀'}` and of the mixed block
`ρ₁ ⊠ S_{d-1} ⊠ S₂` from their decompositions into irreducible pieces. The Lean proof
derives the corresponding tensor presentations. It also derives the infinitesimal conjugacy
of the smaller data from that of the original data, as described in `MixedModels.md`.

## Conventions

Throughout, `X` is the product of the Weil group `weilSubgroup F E` with `SL₂`. The
"diagonal restriction" of an L-parameter `χ` is the family `t ↦ χ (t.1, diag t.1)` on `X`,
where `diag` is `(artinNorm F E).diagonal`. Its second coordinate is a dummy variable. The
infinitesimal parameter `artinLambda F E χ w` is by definition `χ (w, diag w)`, the value of
this family at `t = (w, 1)`. A twisted block `(b, c, l)` with `l > 0` is labelled in
`W × ℤ × ℕ+`, and `shapeBlock F E ρ` is the matrix family of the block with that label.

## Auxiliary results (namespace `MixedModels`)

### Deligne length one

- `expandP (b, c, l)` is the multiset of the `l` labels `(b, c + l - 1 - 2k, 1)`, `k < l`.
  This is the multiset `JacquetLambda.expand (b, c, l)` written with labels in
  `W × ℤ × ℕ+` (`map_bind_expandP`).
- `diag_presents`: if `χ` has the shape `InitialFamilyShape F E χ ρ Γ`, then its diagonal
  restriction is presented (`Presents`) by the blocks `shapeBlock F E ρ` on `Γ.bind expandP`.
  The shape writes `χ` as a conjugate of a block-diagonal sum of the blocks
  `blockEntry F E (ρ b) c l`, that is `ρ b ⊗ |·|^{c/2} ⊠ S_l`. By
  `ArthurBlocks.arthurEntry_diagonal`, on the diagonal the factor `S_l` becomes the
  diagonal matrix of the characters `|·|^{(l-1-2k)/2}`, `k < l`. So the block-diagonal
  matrix is, entry by entry, the block-diagonal sum of the blocks `shapeBlock F E ρ` with
  labels `(b, c + l - 1 - 2k, 1)` (after reindexing by an explicit equivalence).
  `Presents.of_fintype` concludes.

### Associated L-parameters of block-diagonal A-parameters

- `arthurStrings (b, a, e)` is the multiset of the `e` labels `(b, e - 1 - 2k, a)`, `k < e`.
  These are the strings of the associated L-parameter
  `⊕_{k<e} ρ_b |·|^{(e-1-2k)/2} ⊠ S_a` of `ρ_b ⊠ S_a ⊠ S_e`.
- `arthur_shape`: if `ψ` is conjugate to a reindexed block-diagonal sum of the blocks
  `arthurBlock (ρ (b j)) (a j) (e j)`, then `associatedArtinRep ψ` has the shape given by
  the multiset `(Σ_j {(b j, a j, e j)}).bind arthurStrings`. The proof applies
  `arthurBlocks` of `Langlands.Endoscopy.Parameter.ArthurBlocksProof`.
- `reindex_blockDiagonal'_unique` reads a block-diagonal matrix with a single block through
  `Equiv.uniqueSigma`.

### Multiset identities of strings

Write `initialStrings` for the strings `(b, l - 1 - 2i, 1)`, `i < l`, of a multiset of blocks
`(b, l)`, and `expand` for `JacquetLambda.expand`.

- `initialStrings_bind_expand`: strings of Deligne length one are unchanged by `expand`.
- `initialStrings_filter_pos`: blocks `(b, 0)` contribute no strings.
- `two_strings`: the strings of `b ⊠ S_{n+2}` and `b ⊠ S_n` together are the two shifts
  `n + 1 - 2i` and `n - 1 - 2i`, `i ≤ n`, of the exponents of `b ⊠ S_{n+1}`. This is the
  Clebsch–Gordan decomposition `S_{n+1} ⊗ S₂ = S_{n+2} ⊕ S_n` at the level of exponents.
- `mixed_expand`: `(mixedStrings b (n+1)).bind expand = initialStrings {(b, n+2)} +
  initialStrings {(b, n)}`. Here `mixedStrings` lists the strings of `b ⊠ S₂ ⊠ S_{n+1}`.
- `diag_expand`: `(arthurStrings (b, n+1, 2)).bind expand =
  initialStrings ({(b, n+2)} + {(b, n)})`. These are the exponents of the diagonal
  restriction of `b ⊠ S_{n+1} ⊠ S₂`.
- `strings_removed`: the strings of the blocks
  `JacquetBlocks.removedA b (d+2) (d+2+2s) (m+2)`, that is of
  `b ⊠ (S_{d+2}^{⊕ m+1} ⊕ S_{d+2+2s})`, are the strings of `b ⊠ S_d^{⊕ m}` plus the
  expansions of `mixedStrings b (d+1)`, of `m` copies of `twists b (d+1) 1` and of
  `twists b (d+1+s) (s+1)`. The proof uses `mixed_expand` and `strings_top` of
  `JacquetLambda`.
- `addedC C` is the multiset of ordinary blocks added in case (c), so that
  `MixedGamma.extendC C Δ = Δ + addedC C` (`extendC_eq`).
- `strings_caseC`: for a chain `C` with `2 ≤ C.m`,
  `initialStrings φ = initialStrings (MixedGamma.base C) +
  ((mixedStrings C.ρ (C.d - 1)).bind expand + (addedC C).bind expand)`.
  `JacquetBlocks.removedA_le` gives `removedA ρ₁ d t m ≤ φ`. The multiset `base C` is
  `φ - removedA ρ₁ d t m` plus `m - 2` copies of `(ρ₁, d - 2)`. With `d = d' + 2`,
  `t = d' + 2 + 2s` and `m = m' + 2` the identity is then `strings_removed`. This is the
  identity of the section "Mathematical content" of `MixedModels.md`, in the form
  `inf Γ = Γ.bind expand`.

## The proof of `mixedModels`

The fields of `MixedGamma.Models c.X C D'` are filled in as follows.

- `source`: the `JacquetGamma.Family` with GL model `τ` and Weil models `I.ρ`. Its `arthur`
  field is the conclusion of `StarShapeStatement` for the realization `c.blocks`. Its
  `standard` field is the last conjunct of `MixedStandardStatement`. Its `infinitesimal`
  field is the hypothesis on `c.X.D.factors`. Its `line` is given by the hypothesis on
  families.
- `n'`, `ψ₀'`, `φπ₀'` and `factors` are `p.residual.G.degree`, `I.ψ`, `I.φ` and `hD'`. The
  field `standard` is `I.coord.shape`.
- `arthur`: `arthur_shape` applied to the Arthur presentation of `I.ψ`. The given list of
  triples turns the strings into `initialStrings ((base C).filter (0 < ·.2)) +
  mixedStrings C.ρ (C.d - 1)`. Then `initialStrings_filter_pos` removes the filter.
- `diagonal`: `arthur_shape` for `A`, which is one block `(ρ₁, d-1, 2)`, gives the shape of
  `associatedArtinRep A`. Then `diag_presents` presents its diagonal restriction, which is
  `associatedArtinRep (diagonalA A)`, on Deligne-length-one labels.
  `initialFamilyShape_iff_presents` turns this back into a shape, and `diag_expand`
  identifies the strings as `initialStrings ({(ρ₁, d)} + {(ρ₁, d-2)})`.
- `swap`: `arthur_shape` for `swapRep A`, presented as one block `(ρ₁, 2, d-1)`. The
  presentation of `A` is reindexed by the swap of the last two tensor factors
  (`reindex_blockDiagonal'_unique`). Its strings are `mixedStrings ρ₁ (d-1)`.
- `infinitesimal`: `diag_presents` presents the diagonal restrictions of four parameters
  on Deligne-length-one labels:
  - `ψ₀`, on `(initialStrings c.X.φ₀).bind expandP`;
  - `φ_{π₀}`, on `(extendC C I.Δ).bind expandP`;
  - `ψ₀'`, on `(initialStrings (base C) + mixedStrings ρ₁ (d-1)).bind expandP`;
  - `φ_{π₀'}`, on `I.Δ.bind expandP`.

  `strings_caseC`, transported along the injective map `initialLabel`, rewrites the first
  multiset as the third plus `(addedC C).bind expandP`. `extendC_eq` rewrites the second
  as the fourth plus the same multiset. `Presents.exists_blockDiagonal` gives one common
  block-diagonal family `Q` on `(addedC C).bind expandP`. Then `Presents.blockSum` makes the
  diagonal restrictions of `ψ₀` and `φ_{π₀}` simultaneously conjugate to the block sums of
  those of `ψ₀'` and `φ_{π₀'}` with `Q`. The hypothesis `JacquetGamma.Infinitesimal` on
  `c.X.D.factors` makes the diagonal restrictions of `ψ₀` and `φ_{π₀}` conjugate
  (`JacquetLambda.simConj_of_units` composed with the first projection). Cancelling `Q`
  with `SimConjCancelStatement` makes those of `ψ₀'` and `φ_{π₀'}` conjugate.
  `SimConj.exists_units` gives the conjugating matrix, and evaluating at `t = (w, 1)` gives
  `JacquetGamma.Infinitesimal I.factors`. Rewriting with `hD'` gives the field.

The elaboration of the main theorem exceeds the default heartbeat limit. It is compiled
under `set_option maxHeartbeats 1600000`.
