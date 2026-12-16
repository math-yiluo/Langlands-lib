# The geometric Chevalley quotient is canonical

`Langlands.AbelianScheme.chevalleyQuotientInvariance` proves
`ChevalleyQuotientInvarianceStatement` by combining the following two results.
All kernels are scheme-theoretic. The hypotheses on each given quotient are
those of `IsGeometricChevalleyQuotient`.

## Uniqueness

`GeometricChevalley.desc` gives the universal mapping property for maps to
abelian varieties. For a quotient `q` of `G`, the restriction of any such
homomorphism to the kernel of `q` is trivial by
`eq_one_of_smooth_connected_affine_of_proper`. Indeed, the kernel is smooth,
connected and affine, and the target is proper and commutative. The smooth
surjection `q` is faithfully flat and locally of finite presentation, so
`FppfHomDescent.existsUnique_hom` gives a unique factorization.

Given an isomorphism of source groups, `GeometricChevalley.comparison` descends
the second quotient composed with the isomorphism and the first quotient
composed with its inverse. Uniqueness of descent shows that the resulting maps
are inverse. The commutative square then gives an isomorphism of the kernels
by `GroupScheme.kernelSquareIso`. The kernel is nonempty, and the relative
dimension is unchanged by an isomorphism, so `kernel_dimension_eq` gives
equality of the two kernel dimensions.

`chevalleyQuotientUniqueness` specializes to the identity isomorphism of the
source and uses uniqueness of descent once more to show that the compatible
isomorphism of abelian varieties is unique. Applying the dimension comparison
to two witnesses of `HasAffineDimension` gives equality of their indices.

## Extending the field

`chevalleyQuotientBaseChange` uses the pullback square for the underlying
morphism of the quotient to preserve smoothness and surjectivity. The
connected kernel is geometrically connected over the field, and smoothness
makes its structure map universally open. Hence the base-changed kernel is
connected. Affineness, smoothness and any specified smooth relative dimension
are stable under base change. `GroupScheme.kernelBaseChangeIso` identifies this
pullback with the actual kernel of the new quotient. These facts transport
each witness of `HasAffineDimension` to one over the extension field.
