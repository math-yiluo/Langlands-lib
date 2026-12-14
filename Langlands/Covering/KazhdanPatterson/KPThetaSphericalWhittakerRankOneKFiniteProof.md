# Spherical Whittaker rank one on compact-finite vectors

The proof uses the separation of the finite and infinite arguments suggested by
Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 126. The common linear form
is required to work for every intertwiner and every allowed evaluation point,
including arbitrary archimedean coordinates.

For a cover of degree at most two, apply
`kpThetaSphericalWhittakerRankOneKFiniteSmallDegree`. For larger
degrees the field contains a primitive root of unity of order greater than two,
so it has no real places. `kpThetaWhittakerInfiniteFactor` gives one infinite factor
for all the Whittaker coefficients under consideration. Applying
`kpThetaFixedInfiniteFactorImage_of_inputs` to the global kernel comparison
`kpExceptionalGlobalKernelKFinite` and the continuation theorem
`kpEisensteinContinuationKFinite` places the residues with that factor in the
image of one intertwiner from the
tensor product at the selected finite places. Apply
`kpThetaSphericalWhittakerRankOneKFiniteProperties_of_infiniteFactor` to compare
the coefficients with that intertwiner's coefficient at the identity. The
uniform bounds needed there follow from `kpExceptionalUniformBounds`.
