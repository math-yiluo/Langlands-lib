# Block scalar commutators from the ambient diagonal law

`HasKPAmbientBlockScalarCommutator` asserts the determinant formula for the commutator with a lift of a block scalar. `ambientBlockScalarCommutatorCharacter` proves it using the diagonal law for the ambient cocycle. On diagonal elements of the Levi, the torus commutator formula gives a total determinant term divided by a product of Hilbert symbols on the blocks. The proof extends this identity to each general linear factor because a character into a group of exponent \(e\) is determined by the diagonal torus when \(e\) is nonzero in the field.

`ambientCocycleRatio_blockScalar_of_det_power` specializes the calculation to a matrix with determinant an \(e\)-th power. In the order with that matrix first, the ratio is the inverse of \(\prod_j H(\det m_j,t_j)\). This is the block scalar calculation used to evaluate the centralizer character on uniformizer representatives in the proof of Kazhdan–Patterson (1986), Theorem 5.2, p. 212.
