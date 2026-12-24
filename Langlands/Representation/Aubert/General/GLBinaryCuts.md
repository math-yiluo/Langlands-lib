# Intrinsic simple roots in the two-block Levi

Use the diagonal torus in the upper chamber of $\mathrm{GL}_{a+b}$,
with $a,b>0$. The finite set `binaryRoots` consists of the ambient roots
inside the two blocks of sizes $a,b$. The bijection `faceLeviRootEquiv`
identifies the simple roots of the Levi scheme with this set.
`binaryOrder` orders those intrinsic roots by the positions of the
corresponding ambient matrix edges.

`binaryEdges` is a `CutComplex.SplitOrder` for this order. The first
embedding uses the positions $i$ for $0\le i<a-1$, the second uses
$a+j$ for $0\le j<b-1$. The two embeddings are increasing, every image
of the first precedes every image of the second, and `edge_cases` from
`GLBinaryRefinement` gives coverage. This also works if one or both
ranks equal one.

For cut sets $s,t$ in the two blocks, `binary_complement` describes
the ambient image of the intrinsic simple roots left after removing
the union of the two embedded cut sets. It is the root subset of the
flattened refinement. The proof first works with abstract bijections
from edges to ambient roots and from intrinsic roots to the two-block
subset. On each image it applies the membership formula for the union
and `leftEdge_flatten` or `rightEdge_flatten`. Conversely every edge
uncut after refinement was already uncut before refinement by
`cuts_subset_flatten`, so these tests suffice. Specializing the
bijections to `edgeSimpleRootEquiv` and `faceLeviRootEquiv` gives the
claimed identity.
