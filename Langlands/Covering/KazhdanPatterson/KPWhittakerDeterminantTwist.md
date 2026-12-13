# Determinant twists of Eisenstein Whittaker coefficients

`borelWhittakerCoefficient_genuineEisensteinSeries_flat_add_const` computes the
effect of adding the same complex number to each parameter of a flat inducing
family. The Whittaker coefficient is multiplied by the determinant twist at
the evaluation point. At the identity the twist has value one.

The Eisenstein series transforms by `genuineEisensteinSeries_flat_add_const`.
Every block lift in the iterated Whittaker average projects to a unipotent
matrix of determinant one. The determinant twist is therefore constant in
each averaging variable and can be taken out of each integral. This calculation
uses the Borel height deformation and the Whittaker average of Kazhdan and
Patterson, *Metaplectic forms*, §§II.1 and II.2.
