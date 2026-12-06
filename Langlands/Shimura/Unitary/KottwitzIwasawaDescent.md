# Galois descent of similitude points

Let \(S\) be a coefficient field over \(\mathbf Q_p\), embedded in an
algebraic closure \(L\) by \(e\). The geometric chart identifies
\(L\otimes_{\mathbf Q} A\) with a tuple of matrix algebras labelled by the
embeddings of the CM field. In `IsEquivariantTuple`, each automorphism of
\(L/\mathbf Q_p\) fixing \(e(S)\) transports the matrix at a label to the
matrix at the transported label by acting on its entries.
`GeometricChart.coordinatesOver_equivariant` obtains this rule from the
coefficient transport formula for the chart.

For the converse, `GeometricChart.exists_coordinatesOver_of_equivariant`
takes an equivariant tuple back through the chart isomorphism. The
resulting tensor is fixed by the automorphisms of \(L/S\). The geometric
chart identifies \(L \otimes_{\mathbb Q} A\) with a finite product of
matrix algebras, so faithful flatness gives finite dimensionality of
\(A\) over \(\mathbb Q\). In the scalar extension of a rational basis
of \(A\), each coefficient is fixed and lies in \(e(S)\) by the Galois
fixed-field theorem. The same basis over \(S\) reconstructs the tensor
over \(S\) with the given coordinates.

The chart sends the involution to transpose with both indices reversed
at the CM-conjugate label. `pointMatrices_mul_adjoint` writes the
similitude equation in those coordinates.
`GeometricChart.exists_pointMatrices_of_equivariant` descends a tuple
satisfying this equation with a specified multiplier \(m\in S^\times\).
Injectivity of the chart over \(S\) gives the equation in the tensor
algebra, where the involution and the invertible scalar \(m\) give the
inverse of the descended tensor.
