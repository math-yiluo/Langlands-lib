# The finite closed support at Fourier infinity

The support computation in Laumon's proof takes place on the projective
source line over the geometric special point of the target trait. This
module establishes the geometry of the point family in `StationaryPhase`.
[Laumon (1987), proof of Proposition (2.3.3.1), p. 161](https://www.numdam.org/item/PMIHES_1987__65__131_0.pdf#page=32)

`InfiniteFourierSupportGeometryStatement` considers any nonempty open `U`
of the affine Fourier source over a finite field. The associated open on
the special fibre has quasi-compact inclusion. The index
`infiniteFourierSingularPoints k U` is finite, and its point maps are closed
immersions with pairwise disjoint images covering the complement of the
special-fibre open. The statement also gives invertibility of
`finiteFourierTargetPoint k`, the map from the strict residue point to the
special fibre of the identity chart.

The proof pastes the projective-line base-change square with the arithmetic
trait, strict trait and special-fibre pullback squares. The resulting
special-fibre scheme is isomorphic to a projective line over the strict
residue field. Its projection to the original projective line is surjective,
so the pullback of a nonempty source open is nonempty. The complement is
finite by the dimension-one complement lemma. Its points are closed because
the special fibre is Jacobson and the closed points of this finite closed
complement already form a closed subset. Noetherianity of the special fibre
gives quasi-compactness of the open inclusion.

Projection from the special fibre of the identity chart to the strict
residue point is inverse to `finiteFourierTargetPoint k`. Thus the equation
specifying a point over `finiteFourierTargetPoint k` is equivalent to being
a section over the residue point. The residue field is algebraically closed
by its identification with the field of constants. Each point of the
complement therefore has a unique such section, by `pointOfClosedPoint` and
`ext_of_apply_closedPoint_eq`. This gives `infiniteFourierSingularPointsEquiv`.
Sections over the spectrum of a field are closed immersions. Each has a
singleton image, so their uniqueness gives disjointness and their existence
gives the covering assertion.
