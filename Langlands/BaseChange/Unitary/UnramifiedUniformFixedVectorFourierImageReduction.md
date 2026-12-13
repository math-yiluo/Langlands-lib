# Sufficient inputs for the fixed-vector Fourier image

`UnramifiedUniformFixedVectorFourierImageReduction` reduces the Fourier image assertion for a rational Borel and root model to four properties of that same model.

* `UnramifiedBorelIwasawaDecomposition` gives the decomposition by the Borel and the distinguished compact subgroup.
* `UnramifiedHyperspecialChamber` supplies compatibility with torus projection on the level, integral representatives and a strictly positive deformation direction.
* `UnramifiedPolynomialIntertwining` gives polynomial rows for standard operators after clearing the rank-one denominators.
* `UnramifiedIntertwiningGroupoid` supplies the composition law on unitary characters and identifies the operators by their radial limits.

The conclusion is `UnramifiedUniformFixedVectorFourierImage`. Thus a linear map preserving a fixed space and commuting there with the uniformly normalized self-intertwiners of the stabilizer agrees on that space with one group algebra element.

The implication is an internal reduction motivated by the Fourier image argument in Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, Theorem 5.5.3.2 and Lemma 5.5.3.4, pp. 347–349. Polynomial rows suggest interpolating the fixed-space operator across unitary parameters and testing the resulting family using the Jacquet module on free orbits. This formulation requires no comparison with a Schwartz space or a Plancherel measure.
