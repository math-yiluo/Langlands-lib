# Polynomial root subgroups in different matrix representations

The root test `IsDualRoot` in `DualModel` asks for an injective additive family of matrices with polynomial entries and a specified weight under torus conjugation. The following intrinsic versions are derived from that test to allow a change of closed matrix representation.

For a complex group scheme $G$, `PolynomialSubgroup` requires an additive family $u$ of complex points to be the evaluations of a single $G$-point over $\mathbb C[X]$. Applying a matrix representation to this point and commuting with evaluation gives `PolyCurve` in the sense of `DualModel.Curves`.

Conversely, suppose the matrix representation is a closed immersion and the matrices of $u$ form a `PolyCurve`. The polynomial matrix is invertible over $\mathbb C[X]$ by the additive law, which gives its inverse by substituting $-X$. The result `polynomial_mem_affineRange` of `DualModel.Tangent` lifts the matrix to a polynomial point because every evaluation belongs to the image. Injectivity on points identifies its evaluations with $u$ and gives the additive law in $G$.

`IsPointRoot` uses injective families satisfying `PolynomialSubgroup` and the original nonzero weight and conjugation conditions in $G(\mathbb C)$. If the rational image of a closed representation equals the dual subgroup, `isDualRoot_iff` identifies `IsDualRoot` for the composite torus map with `IsPointRoot`. In one direction lift every matrix using the image equality and pull back the equations by injectivity. In the other direction take the matrix of each point.
