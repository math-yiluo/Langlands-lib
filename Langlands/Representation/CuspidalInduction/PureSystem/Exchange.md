# Comparing parahorically induced classes across apartments

`exchange_classes` is a classwise consequence of the argument of
[`FlatModel.exchange`](../FlatExchange.lean#L51). Use a system of compact
open subgroups $K_z$ with invertible pro-orders, equivariant under a
Hausdorff totally disconnected topological group acting on the points.
Let the flat models $F,B$ contain $x$ and let
[`Reach`](../FlatExchange.lean#L23) provide $g$ and the aligned opposite
subgroups on $B$. Suppose two simple Levi labels induce isomorphic objects
at $x$. For every $z$ on $F$ there is a linear equivalence from the object
induced at $z$ to the second one induced at $gz$, intertwining the actions
via $i\mapsto gig^{-1}$. The same $g$ works for all $z$.

The simple objects on the first flat at $x$ and $z$ have simultaneous
copies in a smooth representation by [Tests](Tests.md). The atom at $x$
belongs to both blocks by the given isomorphism. Use
[`Blocks.compatible`](../FlatBlocks.lean#L22) to align the second pair,
then [`AtPoint.germ_levi`](../GermType.lean#L85) to compare Levi actions.
[`AtPoint.transport`](../FlatMove.lean#L44) places the translate of the
atom at $z$ in the aligned block at $gz$. Undo the alignment and apply
[`Blocks.atom_iff`](../Blocks.lean#L76) to identify this atom with the
second induced object. Finally `copies_conjugate` composes the first copy
isomorphism, translation on the submodule, and the inverse of the second
copy isomorphism. The intertwining equation follows from $(gig^{-1})g=gi$.
