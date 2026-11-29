# Nonvanishing of the upper rational Plancherel density

`upperPackageDensity_ne_zero_of_squareIntegrable` shows that the rational Plancherel density of the
upper package of an irreducible square-integrable representation of the literal standard Levi is
nonzero. This is a consequence of the rational scalar construction of Waldspurger IV.3 and the
formula for the density in V.2.

The standard parameter isomorphism takes the split component of the dynamic Levi to the supplied
split component of the standard Levi. The compatibility of its point map with
`standardLeviDynamicHomeomorph` identifies the rational image with the inverse image of the
original central subgroup. `isSquareIntegrableModCentralSubgroup_pullback` transfers square
integrability for the corresponding quotient Haar measure. The theorem
`DynamicInducedOrbit.DensityPackage.canonicalScalar_ne_zero_of_squareIntegrable` then gives
nonvanishing of the package scalar. The equivalence `plancherelDensity_eq_zero_iff` transfers
nonvanishing to the density, using finiteness of the rank-one gamma product for the split torus.
