# Local action on the positive rational quotient

The family `SimilitudeTensorTest.placeFamily` varies a single retained place in a
fixed adelic tensor and composes the integrated right action on the positive
rational quotient with a bounded operator. The local group can be given in any
topological group coordinates at the place.

The factorization in `vary_product` comes from `adelicPlaceDecomposition`.
Insertion at the retained place leaves the infinite projection, the other
retained values and all level conditions outside the retained set unchanged.
The local pullback therefore cancels the coordinate change on the first factor,
leaving a common function on the kernel of projection.

`projected_placeFamily` applies `ProductTraceAction.projected` to this splitting
and the strongly continuous isometric right translations on the quotient. It
assumes finite rank for every member of the family and covariance of the bounded
operator for the local action. The latter is immediate for the identity operator
and identity automorphism. For the actual quotient twist, `placeAction_twist`
derives it from the quotient translation covariance in
`IsotypicTrace.TwistCovariance` and transport of single-place insertions by the
adelic automorphism, assuming compatibility of the local coordinates with the
twist. This argument imposes no extra normalization of the local Haar measure.
