# Finite left translates for spectral Gram entries

`KPLineGramFiniteStatement` concerns the diagonal `lineGram` for a connected reductive group with a single simple relative root, a positive truncation ray, a closed matrix realization of positive size and an Eisenstein line expansion. Fix the compact subgroup, charts, measures and two smooth adelic tests. In each slot the spectral family is obtained by right convolution with the test.

There is a threshold such that for any finite set of larger radii, almost every real parameter has the following property for every inducing index. One pair of smooth adelic tests with finite left translate spans under the compact at infinity gives exactly the same mixed Gram entries as the original pair at every radius in the set. The new tests may depend on the set, parameter and index. The exceptional null set may depend on the radii.

The statement combines the self-pairing integrability in `EisensteinLineExpansion.truncation` with `KPTruncatedGramFiniteStatement`. It isolates the finite family of identities needed to pass from Maass–Selberg formulas on finite compact spans to the simultaneous approximation in `KPFiniteWeylApprox`.
