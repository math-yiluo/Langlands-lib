# Finite equations for quadratic tangency

`quadraticTangent` proves `QuadraticTangentStatement` by taking a basis of the real subspace of triples $(B,l,c)$ for which $B(y,y)+l(y)+c$ vanishes on the given set. This subspace is finite dimensional because the domain is finite dimensional. The basis triples give the components of a polynomial map by the bilinear and additive closure results in `PolynomialCoordinatesProof`.

The derivative of the component at $x$ on $v$ is $B(v,x)+B(x,v)+l(v)$ by the bilinear product rule. This is linear in the triple, so vanishing on the basis is equivalent to vanishing on the whole subspace. The argument works even at points outside the set.

`QuadraticTangent.vector` applies the scalar test after composition with arbitrary linear functionals. `QuadraticTangent.subspace` tests affine constraints by the annihilator of the target subspace. These are linear algebra consequences of the definition, useful for the matrix and bracket equations of flag coordinates.
