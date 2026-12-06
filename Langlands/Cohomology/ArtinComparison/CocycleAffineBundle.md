# The affine bundle of a regular matrix cocycle

Let \(U_a\) be a Zariski open cover of a scheme \(X\) and let \(\kappa_a\)
be finite sets of coordinates. A regular matrix cocycle \(g_{ab}\) acts from
the coordinates over \(U_b\) to those over \(U_a\). The module constructs the
scheme `totalSpace` and its projection to \(X\) by gluing the relative affine
spaces in these coordinates.

A `Chart` is an open \(W\subseteq U_a\) equipped with the index \(a\).
These tagged subopens form a basis, with a unique arrow between two tags
whenever their underlying opens are ordered by inclusion. If
\(W\subseteq W'\) have tags \(a\) and \(b\), the transition is the
morphism of affine spaces over the inclusion whose coordinate vector is
\(g_{ba}|_W\) times the source coordinate vector. `linearTransition` uses
`AffineSpace.homOfVector` with this matrix product. The cocycle identities
give identity and composition for the chart functor and give the inverse
matrix needed to prove that each transition square is a pullback.

`Scheme.Cover.RelativeGluingData` glues these Cartesian charts and identifies
each affine space with the inverse image of its base open. In particular,
the projection is affine by taking affine subopens of the cover. The
projection is smooth, and it has pure relative dimension \(n\) when the
number of coordinates is \(n\) on each nonempty cover member. Both
smoothness statements follow from the corresponding relative affine-space
property, which is local on the target.
