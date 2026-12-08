# Height bounds for compact-finite block sections

`Block.exists_uniform_heightBound` bounds all compact-finite vectors of an
irreducible admissible block by a fixed power of the matrix height, with a
constant depending on the vector. This is the empty derivative word in the
uniform word-growth estimate.

`exists_uniform_slice_heightBound` assumes polynomial height bounds on the
block functions spanning the compact slices of a section. A product of such
functions is bounded by the sum of their exponents because each diagonal
block has height at most the height of the full block diagonal matrix.
The same estimate holds in their linear span. The compact slices lie in
the image of the section's finite-dimensional compact orbit span under
the slice map. Interpolation gives finitely many basis functions in this
image. Their coefficients are bounded on the compact group by continuity
of the section, which makes the estimate uniform over the compact slices.

`exists_uniform_induced_heightBound` gives a common height exponent for a
normalized induction with fixed parameters and irreducible admissible
blocks. The compact slices lie in the span of products of compact-finite
block vectors. In a parabolic times compact decomposition, the section
is recovered by multiplying its compact slice by the inducing character.
The determinant expansion bounds each normalized determinant and its
reciprocal by a constant times a power of the Levi height. The resulting
logarithm bound controls the character for parameters of either real sign.
The parabolic projection and the uniform height bound on the compact group
then control the Levi height by a constant times the height of the argument.
