# Block scalars on the words of a segment tensor in the root-subset Levi

`centralWordTest_commute` states that a weighted product of central elements
commutes with an element commuting with every factor of positive weight.
`coveredLeviBlockScalarPower_commute_adjacentMerge` states that a lifted block
scalar power in a block other than the merged pair `k, k + 1` commutes with
every element of the cover lying over the merged Levi. Its block-scalar matrix
equals the block scalar of the merged shape
(`blockScalar_mulSingle_eq_of_adjacentSingleton`), which commutes with that
Levi; `coveredLeviBlockScalarPower_conj` lifts this to the cover when the
exponent annihilates the coefficients.

The remaining results use the family of covers `(K s) ⊗ determinantTwist H c`
over a nonarchimedean local field, with coefficients `μ_n(F)`, `n` nonzero in
`F`, and a segment `Δ` of these covers. Let `τ` be a metaplectic tensor of the
segment family for a comparison `m` and central character `ω`
(`IsGenuineMetaplecticTensorProduct`), and pull it back to the uniform
root-subset Levi along `kpShapeLeviEquiv`.
`KPSegment.uniformWord_blockScalarPower_action` states that the lifted scalar
power in block `i` acts on the block-permutation word `e` of this pullback
(`kpUniformWord`) by the scalar of the member `e(i)`. The conjugated tensor is
a tensor of the permuted family
(`IsGenuineMetaplecticTensorProduct.uniform_permutation`), and the block scalar
acts on a tensor through its block factor
(`IsGenuineMetaplecticTensorProduct.blockScalarPower_action`).
`KPSegment.blockScalarStandard_mem_center` and
`KPSegment.blockScalarStandard_commute` give centrality in the root-subset Levi
and commutation with the merged Levi for singleton blocks.
`KPSegment.exists_blockScalarStandard` combines them with the geometric scalars
of `KPSegment.exists_geometric_scalarPower_eigenvalues`, for a step of positive
exponent and an irreducible base, using an element of `Fˣ` of absolute value
below one.
