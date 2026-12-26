# Constructing a swap-fixed key

`indexParameter` proves `IndexParameterStatement` by constructing the
representative on the Weil group `G.Weil` of the index and inflating it
to the Arthur source along the Weil projection.

The helper `IndexParameter.finish` takes a continuous representation of
`G.Weil` of finite image whose matrices square to the identity and whose
inflation meets the tests of `Index.Fits`. Each matrix is semisimple
because it is annihilated by the separable polynomial \(X^2-1\). Finite
image gives boundedness: the range is finite, hence closed and compact.
The inflation is constant on the Deligne and Arthur special linear
factors, so its matrix entries there are constant polynomials and
`AlgebraicA` holds. It is trivial on the Arthur factor, which is
`TemperedA`, and precomposing with the exchange of the two factors
(`swapHom`) does not change it, so its class is fixed by `swapClass`.

For the trivial representation the identity matrix supplies a symmetric
invariant pairing. In even dimension the standard symplectic matrix,
reindexed from two copies of the half-dimensional basis, is
skew-symmetric with square \(-I\); its negative is its inverse.
`parityMatrix` converts these matrix identities into the required
`HasParity` assertions with signs \(1\) and \(-1\). This covers odd
special orthogonal indices (sign \(-1\) in degree \(2n\)), symplectic
indices (sign \(1\) in degree \(2n+1\)) and split even orthogonal
indices (sign \(1\)), each with trivial determinant, which is the
discriminant character in the split case. It also covers unitary
indices, whose sign is \((-1)^{n-1}\): a negative value requires
\(n-1\) odd, so \(n\) is even. At \(n=0\) the exponent in the
definition is natural subtraction and the sign is \(1\).

For a nonsplit even orthogonal index the validity condition of
`Index.evenO` forces positive rank. Put the quadratic character on the
first diagonal entry and ones elsewhere (`IndexParameter.diagLine`).
This is a continuous homomorphism with at most two values. Each matrix
is symmetric and squares to the identity, so the identity Gram matrix
is invariant and gives sign \(1\). The product of the diagonal entries
is the quadratic character, which is the prescribed discriminant
character.
