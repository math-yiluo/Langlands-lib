# Transport of a Levi presentation

`swapPresentation` proves `SwapPresentationStatement`. It applies
`swapPresentationOf`, which deduces `SwapPresentationStatement` from
`SwapLabelsStatement`, to `swapLabels`, the proof of
`SwapLabelsStatement` in `Langlands.Endoscopy.CoTempered.SwapLabelsProof`.
This proves the component group comparison used in the tempered and
co-tempered inductions of AGIKMS §6.3, pp. 105–106.

## The first assertion

`SwapLabelsStatement`, applied at the given key and tempered parameter,
gives an equivalence of good occurrences. It sends each occurrence to one
with the permuted label, and it preserves isomorphism classes and
dimensions. `PacketTable.Swap.ofReindex` turns it into a swap with the
given tempered parameter. `PacketTable.Swap.blocksOfReindex` gives the
matching `PacketTable.Swap.Blocks`, whose formula on generators sends each good
generator to the generator of the corresponding occurrence. Two
occurrences of one label have equal generators (`Packet.GoodFamily.gen_eq`), so
every good generator goes to the generator of any occurrence of its
permuted label. This is `SwapComponent`.

## The second assertion

Apply `SwapLabelsStatement` to the ambient key and to the residual key of
the presentation. On traces, the conjugate-dual character formula of
`BlockParameters` commutes with the exchange identity of `ExchangesAt`.
Linear independence of the block characters identifies the two resulting
labels. Thus swapping each general linear label preserves conjugate
self-duality. The permutation preserves dimensions, which gives the
balance and boundary conditions. In the empty case the two swapped keys
agree, because `swapClass` is an involution on parameter classes.

Use the ambient and residual equivalences of good occurrences to
transport the old placement of the residual occurrences and of the two
copies of every good slot. The good slots correspond because the
permutation preserves good type in both directions. For each of the two
given swaps, `SwapComponent` makes the occurrence equivalence a
`PacketTable.Swap.Blocks`, and `PacketTable.Swap.Blocks.quotient_mkQ` identifies its quotient map with
this reindexing on the free coordinates. Extension by zero commutes with
the reindexings on each basis vector, by the definition of the new
placement. Linearity then gives `Aligned` for every residual coordinate
vector.
