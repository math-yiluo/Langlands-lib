# The block tensor and conjugation by whole-block covers

The external tensor of the whole-block actions and the tensor of the power
restrictions act on the same vector space. `coveredLeviBlockPowerTensor_apply`
identifies their operators on a determinant-power tuple and its image in the
covered Levi. Surjectivity of the projection of determinant-power tuples gives
the other direction, so the two restricted actions have the same operators.
This is the coefficient-product quotient used for the block tensor.
[Mezo, §4, (3) and Step 1](https://doi.org/10.2140/pjm.2004.215.85)

`isIrreducible_blockCoverExternal` proves irreducibility of the external tensor
of irreducible genuine smooth block representations for a countable coefficient
group. The local splitting in each block gives a second countable group and
hence countable dimension of its irreducible smooth representation. Schur's
lemma in countable dimension gives the scalar endomorphism hypotheses of
`FiniteTensor.isIrreducible_external`.

`coveredLeviBlockPowerTensor_conj` uses blockwise conjugation and surjectivity
on the power subgroup. The operator of a whole-block tuple carries the action
of a determinant-power element to that of its conjugate by the tuple's lift.
Consequently `exists_coveredLeviPowerRestriction_intertwining` applies the
finite-index transfer lemma to two nonzero maps out of the block tensor.
For an irreducible first target, it yields a nonzero intertwiner between the
two restrictions to the determinant-power subgroup.
