# Finite factorization of the flat intertwining integral

`kpArchimedeanProfileIntegral` integrates a fixed right slice against the
archimedean part of the flat height. `kpFiniteCoefficientIntegral` integrates
an evaluation coordinate of the right-slice expansion against the finite
part of the height. Both use the inversion coordinates of the Weyl element.

`integrable_kpIntertwiningSeparatedWeights` starts from the integrable spherical
majorant in `KPSectionIntertwiningMajorant`. The change of measure from
`AdeleHaarProduct` and the height identity from `KPIntertwiningSeparatedKernels`
express it as a product of strictly positive weights. Nonzero factor measures
allow Fubini to select an integrable slice in each direction. Dividing by the
positive weight of that slice gives the two integrable majorants.

`kpBorelIntertwiningIntegral_eq_sum_separated` applies these majorants to the
pointwise expansion from `KPIntertwiningSeparatedKernels`. Each archimedean
profile is a fixed right translate of the section, and each finite coefficient
is a finite linear combination of section values at fixed translates. The
spherical bound and the bound for right translation by a compact set give
integrability of each factor when the exponent shifted by the real part of
the parameter is dominant. Fubini and integration of the finite sum then give
the announced factorization with the measure normalization from
`AdeleHaarProduct`.

`kpBorelIntertwiningIntegral_eq_sum_fixedLevelProfiles` also factors an integral
when the finite coefficients come from test sections in a common fixed-level
slice expansion. The input section bounds the archimedean integral, while the
test sections bound the finite integrals in `kpFixedLevelFiniteCoefficientIntegral`.
The result uses integrability of the two separated weights directly.
`integrable_kpIntertwiningSeparatedWeights_of_integrable` obtains these two
conditions from any integrable spherical weight on the adelic inversion coordinates.
