# The comparison on the disc of a regular centralizer

`HasDiscComparison` relates a group scheme over the disc to the fixed
Weil group for the cameral algebra of the geometric arc. It asks for a
natural homomorphism on affine points, invertible on generic tests, with
the pointwise injectivity and infinitesimal lifting in
`FixedWeil.TangentComparison`.

The construction applies the description by root conditions in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §2.4, to the comparison
of §3.8, pp. 48–49. Given an isomorphism of affine points with the root
functor, `hasDiscComparison_of_root` pulls back its composite with the
root inclusion. The discriminant becomes a unit on the puncture, where
the inclusion is invertible. The tangent comparison follows from
`Cameral.tangentComparison_root`. Postcomposing with `discCoverIso`
changes to the cover over the residue field. Naturality at the reduction
of dual numbers transports the lifting property across this isomorphism.

For `hasDiscComparison_localCentralizer` the lattices are finite free
by transport from the split torus, and `discCoordinates_spec` identifies
the pulled-back group with the local centralizer. Finally,
`hasDiscComparison_of_factorization` takes the two statements
`CameralComparisonStatement` and `CameralFactorizationStatement` as
explicit hypotheses and obtains the required root isomorphism from them.
