# Normalizing scalars on the three parameter spaces

For folded inversions \(I\), weight inversions \(J\) and an additive
shift \(s\), `spectralProduct` multiplies the inverse lambda constants
over \(I\) by the signed block factors over \(J\). A negative weight
uses the dual of the opposite block, as in `RelativeGrading.signedPinned`.
`SpectralProducts` records equality of scalar functions for the first,
second and direct lifts. The second set of inversions is in source
coordinates, so a parameter of the intermediate Levi is pulled back by
the inverse of the first lift.

For a classical `RootModel` with `SplitShape`, `spectral_axis` evaluates
each supported weight on a transported trace axis, with its degree, at
an arbitrary complex parameter. The result is the shift obtained by
lifting that parameter through the spanning central cocharacters.
`spectral_products` applies `integral_scalars` to the same lift and
uses the parameter equivalence for the second scalar. It assumes the
two classical path realizations, standard Levis, relative signed
permutations, the indicated regular levels, and compact representatives
acting as prescribed on the split centres.

These are equalities for the chosen scalar functions with Lean's
pointwise conventions for inversion. They give no regularity assertion
about the individual factors at poles.
