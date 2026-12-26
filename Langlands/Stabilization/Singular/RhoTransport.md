# Independence and extension of the central character

In *Sign changes in harmonic analysis on reductive groups* (1983), p. 292,
Kottwitz uses the independence of the character on the center from the choice
of torus and positive roots, its invariance under automorphisms, and restriction
of the resulting class under extension of the ground field. `RhoTransportStatement`
expresses the pointwise character comparison used in these arguments.

Suppose two groups with split pinnings over a field $K$ of characteristic zero
have sign characters satisfying `IsRhoSign`. If a group scheme isomorphism sends
a point in the abstract center of the first point group to one in the center of
the second, the two integer signs are equal. The isomorphism need not respect
the pinnings. In particular the identity compares two pinnings on the same
group.

The second assertion allows the first group and its pinning and character to be
specified over a field $k$ with an algebra structure on $K$ over $k$. The
isomorphism is then from the scalar extension of the first group to the second,
and the source point is extended before applying the isomorphism. The same
comparison holds at corresponding central points. Both assertions take the two
characters and the centrality of both points as hypotheses. They rely on inner
alignment of the based root data, the characterization of the Weyl vector by
its simple-coroot pairings and naturality of character evaluation.
