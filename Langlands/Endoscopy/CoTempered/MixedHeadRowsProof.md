# Component maps at the residual and ambient ranks

`mixedHeadRows` proves `MixedHeadRowsStatement`, the component calculation
for the mixed parameter in AGIKMS §7.6, Lemma 7.6.1 (v3, pp. 133–134).
With $n+1=2x$ in the notation of the lemma, the mixed block has lengths
$(n+1,2)$. Its diagonal contributes lengths $n+2$ and, if $n>0$, $n$,
both with Arthur length one. The theorem takes the diagonal construction,
presentation, placement and component map statements as hypotheses.

## One diagonal presentation for every inner choice

Apply `MixedDiagonalKeysStatement` with `MixedPresentationStatement`
before choosing the inner parameters. This gives a single presentation
$p$ with the same GL block as the hatted presentation $q$, the same
residual and ambient group indices, and tempered diagonal parameters.
`PacketTable.unique` turns the group index equalities into the catalog
group equalities needed for the maps.

Write $M$ for the mixed data and $N$ for the same data with the GL pair
adjoined to the base. The tensor catalog shape reads off the Arthur length
of every named block. The occurrence of the distinguished line at the
lower endpoint of the chain justifies the dimension formula on that line.
The residual mixed and diagonal parameters have zero bad part, so each
of their new blocks has good type by membership. `StandardRange.sign`
carries these tests to the ambient groups.

The swap of the GL name gives a block of Arthur length one. Here the
replacement uses the identity on Weil lines, so extending the base adds
two copies of that block. By multiset addition, adjoining the pair commutes
with forming both the mixed residual multiset and the diagonal multiset
(`extDiag`). These are equalities of the full multisets and hold for
either type of GL block.

The local argument `rows` now applies `MixedHeadMapsStatement` with
`MixedHeadPlacesStatement` twice, first to $M$ and then to $N$. It uses
the two rank changes to compare the good-type tests with those of the
inner parameters. The inner multisets have only Arthur lengths one, so
`PacketTable.Presents` gives temperedness at both ranks. The two maps
satisfy `Maps.Laws`, including the determinant, correction and split
identities. The ambient laws hold for every compatible placement.

## The marked occurrence and the empty base

For an `InnerPresentation`, `align` compares the two GL occurrences marked
by `false` whenever both exist. Their labels agree. The occurrence in the
mixed parameter has Arthur length one, so it cannot be the new block of
Arthur length two. It must come from an old position. The lemma `position`
swaps that preimage with the marked inner position. The swap preserves all
labels, even when several positions carry the same block. The universal
ambient laws still apply, and `Maps.Laws.old` gives the required equality
of basis vectors under restriction. Each presentation has just one GL
index, so this handles all pairs of marks. If either mark is absent,
`Rows.Aligned` is vacuous.

When `natBlocks` of the base is empty, preservation of cardinality under
`Multiset.map` implies that the original base is empty too. For any
`InnerKeys`, `empty` and `restore.blocks` give the two inner multisets,
and `Restores.change` supplies the ambient rank change. Applying `rows`
directly gives the required maps and temperedness even for the split
plane. This clause requires neither an inner presentation nor alignment.
