# Reversing uniform metaplectic tensor products

Take a metaplectic tensor for a uniform block shape and conjugate
its covered Levi action by a lift of the block reversal matrix.
The conjugation fixes the coefficient subgroup and the ambient
center, so it preserves the prescribed genuine scalar action
and central character. Irreducibility is preserved by the group
equivalence defining the conjugation.

On the determinant-power preimage, `uniform_reverseLift_powerProjection`
computes the conjugation by reversing the factor tuple. The comparison
`coveredLeviPowerTensor_projection` reads the corresponding actions on
the two external tensor products. The finite tensor reindexing along
`Fin.revPerm` intertwines those actions. Precompose the given nonzero
power-tensor map by the inverse reindexing to obtain a nonzero map for
the reversed tensor. The original vector witnessing nonvanishing is
transported by the forward reindexing.

This proves the reversal property for the tensor criterion in
`GenuineMetaplecticTensorProduct` with any block comparison
and any fixed ambient central character. It applies to the two
orders of the segment factors in Kaplan, Lapid and Zou, Proposition 7.2.
