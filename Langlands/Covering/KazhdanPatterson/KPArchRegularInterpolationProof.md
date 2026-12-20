# Exact interpolation in the regular pullback graph

`kpArchRegularInterpolation` proves `KPArchRegularInterpolationStatement` using finite-dimensional linear algebra and the cutoff convergence in `kpArchRegularGraph`.

By `kpPureArchimedeanCover` and `kpArchCharacterDensity`, the chosen covering characters have locally integrable densities. Append these to the prescribed family of densities. Integration against each is a complex linear functional on smooth compactly supported tests, since multiplication by a test yields an integrable function.

Record all the functional values of a test in a vector, adjoining one coordinate equal to 1. The vectors of cutoff tests starting at index $N$ converge coordinatewise to the vector of the original test. The range of the map taking finitely supported coefficients to linear combinations of these cutoff vectors is closed by finite dimensionality. Hence the limit has an exact finite expansion. Its constant coordinate gives the sum of the coefficients, including when both families are empty.

Take this combination of the cutoff tests. It belongs to the first projection of the linear graph from `kpArchRegularGraph`, so it has a smooth compact ordinary pullback and the required regular support and central transformation law. Pointwise evaluation gives the stated multiplier formula and support inclusion. The other coordinates of the vector give both sets of equalities, with the character densities converted back to traces. No assertion of convergence uniform over representations is needed.
