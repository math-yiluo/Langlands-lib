# Proof of the exceptional identity subgroup criterion

`Langlands.Endoscopy.Classification.orthogonalTests` proves [`OrthogonalTestsStatement`](OrthogonalTests.md).

For $m>0$ choose opposite basis vectors in one hyperbolic plane and the first vector of the binary plane. The two determinant-one [orthogonal shears](../Classical/EvenOrthogonalSeparatingPoints.md) using the opposite vectors and this same binary vector do not commute. Apply their products to the second hyperbolic vector and compare the first binary coordinate. Transport along `Comparison.specialEquiv` gives the assertion for the matrix group.

For $m=0$ write the first column of a matrix as $(a,c)$. Applying the invariant form to the first basis vector twice gives $a^2-dc^2=1$. Orthogonality to the second column and determinant one then force the second column to be $(dc,a)$. Direct multiplication proves commutativity.

If $d$ is nonsquare, the [norm lattice](../Classical/EvenOrthogonalNormLattice.md) consists of the vectors with $x^2-dy^2$ integral. Preservation of the Gram form implies preservation of this expression by cancellation of the nonzero scalar two in $F$. Both the matrix and its inverse therefore preserve the lattice. Thus the whole group equals the [compact stabilizer](../Classical/EvenOrthogonalNormModel.md).

On the table, the identity subgroup is the full group in the connected families and at the trivial even orthogonal endpoint. In positive even orthogonal dimension its index is two by `PacketTable.components`. Transport commutation and compactness through the specified isomorphism and use the discriminant condition. The two alternatives of `PadicTests` follow by separating the split binary index from the nonsplit one.
