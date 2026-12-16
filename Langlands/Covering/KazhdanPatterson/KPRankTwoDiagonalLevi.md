# Diagonal coordinates on the standard Levi of GL₂

Use the standard parabolic family of the diagonal torus with decreasing
cocharacter. The singleton shape has no interior edges, so its index is
the empty simple-root subset. The map to the two blocks of its adelic
Levi is injective by the closed immersion in GL₂ and surjective by the
block description of the standard family. Each block has size one and
is recovered from its determinant. This proves commutativity and gives
the surjective homomorphism `diagonalLevi` from pairs of idèles. Under
the matrix realization of the ambient group it sends a pair to the
diagonal matrix of its entries.

`diagonalLevi_log` evaluates each block height by the determinant of the
corresponding scalar matrix. Thus `diagonalLevi_relative` gives one half
the difference of the logarithms of the two idèle norms for the centered
first block parameter.

`diagonalLevi_halfModulus` transports the half modulus through the
isomorphism from the standard parabolic to the matrix block parabolic.
The Levi inclusions commute with these isomorphisms by cancellation of
the parabolic immersion. The block scalar formula for the half modulus
then applies. Its product has a single contributing pair of indices,
which gives the positive square root of the ratio of the first idèle norm
to the second.
