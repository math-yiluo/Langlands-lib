# Finite orthogonal sums under normalized induction

Fix a parabolic pair `P` of a linear real reductive group and an exponent `ν`.
`ParabolicPair.normalizedInduction_orthogonalSum` proves that a finite orthogonal
sum of Hilbert representations of the zero Levi gives an orthogonal sum after
normalized induction. The inputs are equivariant isometric inclusions with
pairwise orthogonal images and a surjective sum. The output supplies inclusions
with these same properties for the induced representations. The summands may
be reducible.

The construction uses the induced model and Hilbert norm of Knapp,
*Representation Theory of Semisimple Groups* (1986), Ch. VII, §1, (7.2),
printed p. 168. At fixed `P` and `ν`, a bounded Levi intertwiner preserves
smooth covariance by postcomposition and commutes with the iterated
derivatives along one-parameter subgroups. The resulting bounded map on the
ambient `L²(K)` spaces restricts to the closures of the smooth images.
`normalizedInductionMap_intertwines` proves equivariance by commutation with
left translation on the dense smooth images.

Integrating the pointwise inner products on `K` preserves isometry and
pairwise orthogonality of the inclusions. Their adjoints recover the individual
coefficients of the inducing sum and intertwine the Levi actions because the
sum is equivariant. Applying normalized induction to these bounded
coefficient maps provides a preimage of every vector under the induced sum.
The reconstruction identity holds almost everywhere in the compact model.
