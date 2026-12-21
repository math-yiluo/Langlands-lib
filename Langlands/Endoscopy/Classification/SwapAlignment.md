# Ordered endoscopic factors under interchange of the two SL₂ groups

In the co-tempered argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, Theorem 5.4.1,
the comparison of ordered endoscopic identities uses the two factors cut
out by the same component element before and after interchange. The
parameter and component conventions are those of §§1.5–1.6 and 1.10.
`PacketTable.AubertFamily.alignment` constructs the corresponding
`Alignment` for a closed choice of ordered endoscopic data.

## From blocks to keys

`BlockInterchange` gives a permutation on the common block classes that
commutes with the specified self-dual twists. Its traces agree with the
traces after interchanging the two SL₂ arguments. Assume every key has a
block presentation in the sense of `Presents` and complete reducibility
holds for the Arthur representations in `SemisimpleParameters`.
For equal group indices, `key_eq` then identifies the key with permuted
blocks as the original key of the swap. Indeed the presentations sum the
block traces with multiplicity. Character rigidity for semisimple complex
representations gives an intertwining equivalence, whose matrix realizes
equality in the conjugacy quotient. Applying the swap twice recovers the
initial class. `side_eq` applies this argument after moving the common
character twist through the block permutation.

## The component representative

A `Swap.Blocks` bijection of good occurrences gives a representative by
precomposition with its inverse. Expand the component vector in the
coordinate basis and use the generator equations to prove `quotient_rep`.
Reindexing the dimension sum gives `det_rep`, hence the test support
condition survives transport even when the determinant matters.

`Carries` asks for the permutation on the full multiset and on each
indexed good occurrence. Reindexing the nonzero coordinates identifies
the minus multiset. Subtracting it by cancellation in `Generic.split_blocks`
identifies the plus multiset including all paired summands. No individual
choice of half of the paired part is used. `SideChoices` still requires
agreement of group indices and twisting characters separately in each
position. Applying `side_eq` in the two positions gives the required key
equalities. Compatibility of orbital measures or matching tests is a
separate condition.
