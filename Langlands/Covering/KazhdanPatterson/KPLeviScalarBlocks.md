# Spherical scalars from individual power blocks

Fix a comparison from the block cocycle to a covered Levi, and a lifted
integral subgroup in each twisted block. `HasScalarPowerBlocks` requires
scalar fixed-pair coefficients for the restriction along every individual
block inclusion on the determinant-power subgroup. The block level is
intersected with that subgroup. All of these actions use the original
representation space.

`HasScalarPowerBlocks.on_power` assumes compatibility of the power map
with levels. The range formula `powerBlockHom_range` supplies a preimage
of a Levi element with all block determinants in the power subgroup.
`blockCoverPowerCoordinates` turns the preimage into a tuple. The map on
one coordinate agrees with `coveredLeviBlockInclusion`, and an element of
its block level with identity in every other coordinate maps into the
Levi level. This gives the required inclusion of fixed spaces in
`ScalarOnFixedPairs.of_product`.

For a genuine unitary action in rank greater than one,
`HasScalarPowerBlocks.levi` assumes the torus formulas in the blocks,
the Hilbert pairing or its inverse, Mezo's first assumption, and the
tame residue and normalized splitting hypotheses. Under these conditions
`powerBlockHom_isKPBlockLevelMap` proves level compatibility. The
support argument of `ScalarOnFixedPairs.of_levi_power` extends the scalar
identities from the power subgroup to every element of the Levi.
