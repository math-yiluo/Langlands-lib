# The center projection for real adjoint weights

An adjoint endomorphism with a basis of real eigenvalues gives a Levi
algebra at weight zero. Its positive directions generate a right ideal
of the ambient enveloping algebra. `exists_centerProjection_of_real_weights`
constructs the algebra map between the centers whose values lift the
ambient central elements modulo this ideal.

The zero-weight basis is transported along the injective Levi map, and
the positive basis is the restriction of the given eigenbasis.
`relativeEnvelopingDecomposition_of_weight` applies the PBW basis ordered
by real weight, and `RelativeEnvelopingDecomposition.centerProjection`
gives the algebra map. This is the parabolic projection used in Knapp,
*Representation Theory of Semisimple Groups* (1986), Proposition 8.22,
printed p. 225.
