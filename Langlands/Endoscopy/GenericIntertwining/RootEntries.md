# Scalar measures in triangular root coordinates

`RootEntries` gives each signed block root a finite list of scalar positions.
All positions use the same regular additive Haar measure. Each has its own
nonempty compact open test set. `boxes` groups the entries by root, using
finite products of measures and sets. Each box has finite positive mass,
including the empty product of mass one. `flatten_preserving` shows that
forgetting the grouping preserves the product measure by testing measurable
rectangles and factoring the finite product over a dependent sum.

For any finite set of the labels, `Triangular` is a homeomorphism from the
scalar coordinates to a topological group together with a rank on positions.
In each coordinate, the increment caused by left multiplication must depend
only on strictly lower ranked coordinates. `preserves` applies
`finiteTriangularTranslation` to these continuous increments. Pushing the
scalar volume through the homeomorphism thus gives a left invariant measure.
The homeomorphism also transports finiteness on compact sets and positivity
on open sets. This proves `Triangular.haar`. `Triangular.grouped` recovers
the same measure from the root boxes.

This is a measure calculation for the pinned Haar convention in AGIKMS,
arXiv:2410.13504v3, §1.2 p. 17 and §1.7 pp. 23–24. It allows any scalar
additive Haar measure, in particular the self-dual one. Choosing that
measure and identifying the parametrization with the specified root
coordinates are separate inputs.
