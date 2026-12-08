# Continuation of the complex compact-chart integral

Let `F` be a continuous amplitude on the complex rank-one compact group
with values in a complex normed space. Assume its pullback by the polar
chart is smooth for `-1 < t < 1`. The angular average is continuous
everywhere and smooth for `-1 < t < 1`. Its iterated radial derivatives
are the angular integrals of the corresponding derivatives of the
pullback. The proof identifies the angular integral with an interval
integral and uses `contDiffOn_intervalIntegral_with_fderiv` successively.

The compact-chart Mellin formula has spectral variable `2u`. Applying
`endpointNumerator` to the angular average gives `compactNumerator`,
which is holomorphic where `Re(2u) > -(n+1)`. For a complex Banach space
it equals the compact-chart integral multiplied by the factors
`2u + j` for `0 ≤ j ≤ n` on `Re(u) > 0`.

A common bound for the polar amplitude on `[0,1] × [-π,π]` and its
radial derivatives through order `n+1` on `[0,1/2] × [-π,π]` bounds the
matching norms of the angular average by `2π` times that bound. The
compact-parameter estimate for `endpointNumerator` then bounds the
compact-chart numerator.
