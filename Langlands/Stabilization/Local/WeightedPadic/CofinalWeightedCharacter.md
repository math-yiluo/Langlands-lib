# The twisted weighted character from cofinal levels

`CofinalWeightedCharacterStatement` isolates the passage from finite fixed
spaces to the smooth induced representation in `RationalWeightedCharacterStatement`.
Fix one rational chamber system over a nonarchimedean local field of
characteristic zero, a full height lattice and an admissible character.
Assume `RationalChambers.HasCofinalWeights` for each tempered inducing datum.

For each neighborhood of the identity this hypothesis supplies an open
subgroup inside it, a block and an open dense regular set. The block satisfies
`IsWeightBlock`, including the standard intertwining fractions in both
directions, the full fixed space and the continued weight. On the regular
set both shifted families are invariant under ambient translation. Given
**any** other `IsWeightBlock`, if two block vectors give the same smooth
section, their weighted images agree as sections at **every** parameter.
The regular sets can depend on the levels.

The conclusions are those of `RationalWeightedCharacterStatement` for this
system. Each datum has a unique weight acting as prescribed on every block,
with the chamber limit, trace and ordinary specialization in `WeightLaws`.
The weighted trace family exists uniquely and satisfies `CharacterLaws`,
including smoothness, ambient equivariance, rapidly decreasing Fourier
coefficients, reconstruction and the affine height multiplier identity.

This formulation comes from the covering argument for smooth vectors.
A finite set of vectors has a common open stabilizer, so one can use a
block at a smaller level. The comparison hypothesis then relates the
result to blocks outside the chosen family. `BlockRegularityStatement`
implies the cofinal hypothesis by taking an open subgroup in the
intersection of the prescribed neighborhood with the common compact open
subgroup and applying the existence and comparison conclusions there.
