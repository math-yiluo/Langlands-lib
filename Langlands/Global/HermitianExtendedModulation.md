# Quadratic modulation on the extended Hermitian space

`planeModulationCharacter` evaluates the split character on a pair of
linear functionals applied to the real and finite Hermitian values.
Its real parameter uses cycles. `adelicPlaneModulation_box` divides a
radian parameter by $2\pi$ and identifies modulation after normalized
dilation with `realPlaneAction` on a test cut off by a finite box.

For symmetric coefficients, the extended Hermitian value is fixed by
the involution at both sets of places. Thus `frameModulationParameter_trace`
represents each linear functional on these values by a symmetric trace
parameter. `planeTraceValue_add` applied to $-x+z$ expresses the character
at $z-x$ as the product of the two characters and the inverse polar
character. The frequency increment `planeModulationShift` is right
multiplication by these trace parameters, coordinate by coordinate.

As in `HermitianWignerModulation`, `phaseWigner_quadratic` converts this
identity into a shear in frequency, up to a factor of modulus one. The
inverse shear is real linear at infinity and continuous at the finite
places. Its operator norm controls decay and it carries compact finite
support into a compact set. Modulation preserves the original test norm
pointwise and inverse modulation uses the negative parameters. This gives
`planeWignerModulation` as a permutation of tests. Projection to any one
diagonal coordinate and the hyperbolic plane commutes with the shear,
which proves `planeWignerCovariant_modulation`.
