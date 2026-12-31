# Source products in the transfer tensor space

In the proof of Corollary 5.2, Arthur, *A stable trace formula III. Proof
of the main theorems*, §5, pp. 71–73, adds a place with a prescribed
unramified factor. This construction explains the product span needed
for this step, including finite sums of elementary tensors.

For a discrete level $M$, `blockEquiv` identifies the indices used by
`SourceProducts` with the blocks of the transfer tensor space. It sends
`none` to the joint archimedean block and the other indices to the finite
places of $M$. The equivalence uses `M.finite_spec` and `some_mem_blocks`.

`TensorMaps` supplies a linear map from the allowed tests of each finite
source factor into the corresponding local transfer tests. `blockMap` uses
the identity at the archimedean block. `tensor` composes these maps with
the pure tensor map and reindexes the arguments by `blockEquiv`.
`product` then applies `Coordinates.Fits.atLevel`, so its values are
projected discrete tests at $M$.

Suppose the original set of places $V$ is contained in the places of
$M$. `Covers` asks for surjectivity at the finite places of $V$ and a
preimage of the prescribed unit at each added place. Given a pure tensor
at $V$, `Covers.pure` chooses these preimages block by block and reindexes
the tuple to obtain a source product equal to its transition. Tensor
induction gives `Covers.transition_mem` for arbitrary tensors, with the
conclusion now in the span.

`Covers.enlarge_mem` applies when the transitioned tensor has the same
adelic image as a given test at a level refined by $M$. Injectivity of
the component adelic maps identifies the enlarged test with the image
of the transitioned tensor. Mapping the span through `atLevel` gives
membership in the span of `product`. The local maps, coverage of the
specified vectors, and the existence of a suitable tensor with the
required adelic image are hypotheses.
