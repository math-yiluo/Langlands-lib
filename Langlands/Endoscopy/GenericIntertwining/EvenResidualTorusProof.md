# Signed torus values for an even orthogonal residual block

`evenResidualTorus` proves `EvenResidualTorusStatement`. This is a p-adic step in the determinant calculation of AGIKMS v3, Appendix A.6, Lemma A.6.1, for the normalized product of §1.7. The archimedean case is separate.

At a Weil element with both special linear coordinates trivial, the parity matrix conjugates the inverse of the parameter matrix to its transpose. Hence inversion preserves the characteristic polynomial. The even orthogonal condition also gives the discriminant as determinant. Both facts pass through the conjugacy identifying the packet class with the chosen representative, and then to the realization on the base Weil group. By `evenDiscriminant` the determinant is the splitting sign there.

The standard lines of restriction zero are pairs of opposite axes. The sign squares to one by the quadratic character condition. For value one, `classicalResidualDiagonal` supplies reciprocal labels on these pairs. For value minus one, the diagram is nonsplit, so the specified flipped axis belongs to the residual set. `evenResidualDiagonal` puts the minus sign on this positive axis, which is the unique standard line with positive coordinate there. The remaining factors are again reciprocal.

Finally `GLBlocks.fromAxes` extends the positive labels to a lattice homomorphism. Every other homomorphism agreeing with it on the residual axes gives the same diagonal, since negation in the lattice acts by inversion on the values.
