# Permuting a uniform covered metaplectic tensor

The canonical block permutation moves each block in order, preserving the
coordinates inside that block. Conjugation by a lift of the permutation
therefore gives two maps of the same block cover into the ambient cover over
the same linear embedding. They have the same map on the coefficients, so
they agree on that block's determinant-power preimage.

The individual comparisons assemble on the product of the determinant-power
preimages. Reindexing the external tensor intertwines the resulting actions,
and the nonzero map in the metaplectic tensor criterion transports along this
reindexing. Conjugation preserves irreducibility and fixes the ambient centre.
This gives the uniform case of permutation compatibility in Kaplan–Lapid–Zou,
§4.2, for the tensor criterion on the covered Levi.

In the Lean file, `kpGenuineLeviConjugate` conjugates a genuine representation
of a covered Levi by an element normalizing the Levi.
`kpUniformBlockInclusion_conjugation` is the block comparison under the lifted
block permutation, and `IsGenuineMetaplecticTensorProduct.uniform_permutation`
states that the conjugate of a uniform metaplectic tensor of the factors `πᵢ`
with central character `ω`, by a lift of `B.blockPermutation e`, is a
metaplectic tensor of the reindexed factors `πᵢ (e i)` with the same central
character.

The covered-Levi equivalence `uniformPermuteTensorTransport` for an arbitrary lift of a uniform block permutation is described in [Transport of uniform metaplectic tensor products](KPUniformTensorTransport.md).
