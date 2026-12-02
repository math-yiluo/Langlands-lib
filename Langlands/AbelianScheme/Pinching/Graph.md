# Spanning edges of the dual graph

The vertices are the normalization components and each node gives an
edge from its false branch to its true branch. `SpansComponents`
expresses connectedness via predicates on vertices. A predicate
that agrees at the endpoints of every chosen edge must be constant.
`SpansComponents.eq` applies this property to the level sets of
a vertex labeling to conclude that the labeling is constant as well.

`spansComponents_univ` obtains connectedness for all edges from
connectedness of \(X\). The indicator of a predicate with equal values
at both branches descends to a global function by the equalizer. The
descended function is idempotent by injectivity of pullback to the
components. Connectedness makes this idempotent \(0\) or \(1\), and
the component section rings are nontrivial, so the indicator is
constant. The same injectivity into the product, together with a
nontrivial ring of global functions on nonempty \(X\), gives
`nonempty_components`.

`exists_spanningEdges` chooses a set \(F\) of maximal cardinality with
`RealizesEdgeRatios`, meaning any prescribed ratios on \(F\) in any
commutative group in the field's universe can be obtained from vertex
labels. If an edge of the full graph crossed a cut respected by \(F\),
multiply the labels on the side of its true branch by a common factor
to realize its desired ratio while preserving the ratios on \(F\).
Adding the crossing edge would contradict maximality. Thus a predicate
constant across \(F\) is constant across the full graph and therefore
on all vertices.

The two properties of \(F\) implement the spanning tree calculation
for branch ratios. Every edge labeling can be divided by vertex
ratios to make it \(1\) on \(F\). If a vertex ratio labeling is
already \(1\) on \(F\), it is \(1\) on every edge.
[Use in the Picard kernel](../NodalPicardKernelProof.md)
