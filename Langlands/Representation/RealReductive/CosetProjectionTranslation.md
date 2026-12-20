# Coset projections under translation

`GKModule.IsCosetProjection.translation` preserves the projection description
of finite-index induction through tensoring and taking a generalized central
block. Given an identity coset projection $P$ for $X$, the new projection
acts on the translated space by the restriction of $P\otimes 1_F$. Neither
the tensor argument nor the block argument requires finite-dimensionality of
$F$. The generalized central block uses the inner type hypothesis.

The calculation follows from the diagonal actions used to define `GKModule.tensor`
and the restriction defining `GKModule.generalizedCentralBlock`. On a pure
tensor, equivariance for the kernel and Lie algebra follows from the same
properties of $P$. Compression of a translate outside the kernel vanishes
on the first factor. In the coset sum each pair of opposite compact actions
on $F$ cancels, leaving the original identity resolution tensored with $1_F$.
Additivity extends these identities to the tensor product.

The Lie equivariance of the projection gives intertwining for the enveloping
algebra. Thus `generalizedEigenspaceMap` restricts the projection to the block.
The defining equations there follow by inclusion into the whole space,
including the finite sum identity. Combining these constructions gives
`IsCosetProjection.translationMap`.
