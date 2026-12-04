# Haar measure of open sets in second-kind exponential coordinates

`IsExpLieAlgebra.exists_prodExp_measure_real` gives a smooth positive
density for the Haar measure of the image of any open subset of a
sufficiently small coordinate cube.

The local inverse supplied by `exists_haar_density_prodExp` is
continuous on its open domain. Consequently the image of an open
subset of its coordinate ball is the intersection of that domain
with the inverse image of the subset. Choose a continuous compactly
supported cutoff inside the coordinate image, equal to one on the
image of a smaller closed cube. The test-function identity identifies
the weighted Haar measure with the pushforward of the corresponding
weighted coordinate density, by uniqueness for regular measures
tested on continuous compactly supported functions. On a smaller
open set the cutoff is one throughout the image, so the measure
identity gives the integral of the original density there.

The local test-function identity is the Haar density argument for
coordinates of the second kind used by Dixmier and Malliavin,
*Factorisations de fonctions et de vecteurs indéfiniment
différentiables* (1978), §3, proof of Theorem 3.1, step (3).
