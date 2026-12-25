# Constructing the models of both strings

`Langlands.Endoscopy.Classification.blockStrings` proves [`BlockStringsStatement`](BlockStrings.md).

`WeilRow.det_norm` bounds the norm of the determinant on the compact closure of the Weil image. In the chosen coordinates the determinant of the action operator is the matrix determinant. A bounded character has modulus one since a larger value would give unbounded positive powers and a smaller one would do so on the inverse.

`WeilRow.unitary_base` uses supercuspidal determinant compatibility to obtain a scalar character. Surjectivity of reciprocity gives modulus one everywhere. The scalar action therefore gives a unitary central character of the supercuspidal representation. Essential square-integrability becomes square-integrability, and the positive invariant form follows from square-integrable unitarity.

`WeilRow.exists_match` takes the head of the increasing segment and applies the negative midpoint twist. For any matching datum, `WeilRow.discrete` applies centered special square-integrability to this head and the preceding unitary base. Irreducibility survives twisting. This proves the discrete series condition on the first factor and identifies its degree using the supplied size equality.

`blockStrings` takes the Speh quotient of each resulting discrete series. Its degree is the product of the Arthur dimension and the L-part degree. The lemma `matrix_label` transports across the order of multiplication of the two dimensions, passes to the irreducible isomorphism class, and proves admissibility of its chosen representative by the cuspidal embedding theorem. The equality of classes supplies the representation equivalence. Choosing these labels gives the simultaneous assignment. For any given assignment satisfying the same row relations, `WeilRow.discrete` and the quotient identification give `SpehQuotient` on each block, hence on each block of each proper presentation.
