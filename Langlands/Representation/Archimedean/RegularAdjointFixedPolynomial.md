# A polynomial for the regular adjoint fixed space

Discarding the first \(r\) coefficients of a characteristic polynomial
and shifting the remaining degrees down by \(r\) gives a polynomial
that can be evaluated at the endomorphism. If those discarded
coefficients vanish, Cayley–Hamilton places the image of the
resulting map in the generalized zero eigenspace. When that space
is the kernel, multiplying the resulting map by the endomorphism
gives zero.

Conversely, if this product vanishes and the coefficient at degree
\(r\) is nonzero, the range meets the kernel trivially. Indeed, the
polynomial acts on the kernel by multiplication by that coefficient,
and its commutation with the endomorphism makes it vanish on the
range. Rank-nullity then gives complementary range and kernel.

The calculation is polynomial in the entries of the original
matrix. The module implements it universally for a matrix of
indeterminates minus the identity and verifies specialization.

For the group result, let \(G\) be a Hausdorff, second-countable real
Lie group of the Harish-Chandra class with a finite-dimensional
boundaryless model and a left Haar measure on its Borel structure.
Reductivity gives a neighborhood with split abelian fixed spaces and
constant generalized fixed dimension. The initial characteristic
coefficients and the matrix product vanish there. The inner complex
adjoint condition gives continuation across components, so these
equalities hold on the whole group. The generalized fixed dimension on
that neighborhood is therefore the minimum. At a regular element the
first retained coefficient is nonzero, so the fixed space complements
the range of the shifted adjoint.
