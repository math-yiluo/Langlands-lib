# Single interval scalars before and after splitting

`evenIntervalScalar` proves `EvenIntervalScalarStatement`. This is the matrix step in the p-adic comparison of central scalars for AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean case is separate.

The paired general linear action `Even.Chart.glPart` uses the symplectic block matrix with trivial residual component. `GLBlocks.read_scalar` and `GLBlocks.block_eq_sum` identify this matrix, for one scalar minus one, with the interval diagonal. The defining exponents in the even orthogonal and symplectic models agree on these coordinates.

The proof compares the input entries with the charts of `Tempered.evenLeviTopologyStatement`. In the block case `Even.Chart.block_entry` and `Even.Chart.gl_entry` agree because the residual element is the identity. In the wing case `Even.Chart.wing_chart` gives the paired action after conjugation by the wing basis.

Negating an exponent leaves its power of minus one unchanged. `EvenBlocks.sign_diag` applies this on the left and reversed coordinates of the even orthogonal torus: the torus value at minus one does not change when the coordinates of the cocharacter change sign independently. For the same reason the two diagonal entries on the final binary plane coincide. The support condition `isMiddleBlock_wingBasis` then gives commutation of the diagonal with each wing basis, first to cancel the conjugation for the wing chart and then to cancel it in the splitting coordinates, since `Even.splitting` is a wing basis. Base change of the diagonal uses `Even.Geometry.bc_diag`.
