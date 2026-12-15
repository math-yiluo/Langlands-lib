# Scattering expansions for the Borel cutoff basis

`HasCutoffScattering` asks for a common choice of inducing measure, spectral coordinates, basis and Eisenstein functions for the cutoff formula and the standard expansions of left-finite convolutions.

`MinimalCutoffExpansion.atIndex` transports the coroot coordinate and `minimalReflection_parameter` from the bottom member of a standard family to any index whose root set is empty. For the family built from a maximal split torus, `cutoffAtCoroot` starts with the Iwasawa data used in Arthur truncation. It applies `rankOneCutoff` through `familyIwasawa`, writes the complement of the empty index as the singleton simple root, and invokes `corootPairing_eq` to give the normalization with the actual truncation coroot. The nontrivial Weyl parameter works for the specified Levi projection.

`cutoffScattering` retains the measure, coordinates, weight, positive scale, countable basis and cutoff formula from `CutoffExpansion`. For each basis vector and each test left finite at infinity, `exists_convolvedFamily` gives a finite family agreeing with the right convolution at every imaginary parameter. The empty-index parabolic is minimal by `genericMinimalParabolic`. Applying `standardScattering` and `HasStandardScattering.expansion` supplies a `StandardExpansion` for that family, including the Weyl data for every standard target.

The same basis and Eisenstein functions give the absolutely convergent cutoff expansion for all compactly supported continuous tests. The additional scattering conclusion requires left finiteness. Its finite expansions may depend on the vector and the test.
