# Naturality of smooth proper specialization with coefficients

The module compares two schemes smooth and proper over a strictly henselian
local base, each with a finite locally constant coefficient sheaf annihilated
by an integer invertible on the base. A map of the models is equipped with
a morphism from the inverse image of the target coefficients to the source
coefficients.

For each commuting square with the geometric fibre projections,
`geometricFibreCoefficientMap` transports the inverse image of the model
coefficient morphism through the canonical inverse-image comparison for the
square and the chosen fibre coefficient isomorphisms.
`cohomologyPullbackWithCoefficients_geometricFibre` proves that cohomological
pullback with these maps commutes with restriction to the fibres.

`geometricSpecializationIso_naturality` applies this result to a geometric
generic fibre and a geometric special fibre of each model. The two
restriction maps are isomorphisms by smooth proper base change, so the
result follows by cancellation of the generic restriction isomorphism.
