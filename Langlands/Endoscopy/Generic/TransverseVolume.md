# Haar measures and product balls in strict charts

`Transverse.subgroup` applies strict differentiability of the multiplication
error at zero. On a sufficiently small product of closed balls its Lipschitz
constant is at most one. Since the error vanishes at zero, the ultrametric
inequality keeps products inside the chart image of the ball. This image is
compact, open and contains the identity. Compactness gives closure under
inverses by `inverse_mem`.

`Transverse.density` uses `chartVolume` and `normalizeChart` to choose additive
Haar measure agreeing with group Haar measure on compact subsets of a chart
neighborhood. Restrict to such a compact set and test the pushforward on
closed sets. Their inverse images inside the compact set are compact, so the
comparison applies. The resulting finite measures agree on the Borel sets
since closed sets form a generating intersection system.

`Transverse.measures` treats two charts on the same product. Start with
additive Haar measures giving each factor of the box mass one. Haar uniqueness
relates the product to the two densities above. For the ordinary chart `r`,
rescale group Haar measure and pull back along the compact open subgroup
inclusion. Inverse coordinates push this measure to the normalized product,
so the moving marginal has the prescribed mass and the subgroup measure is a
probability. Right translates are again Haar probabilities and hence equal to
it. For the twisted chart `q`, absorb the density factor in the second
additive Haar measure, leaving the moving marginal unchanged. Left translation
by the base point preserves group Haar measure and gives the claimed
restriction formula on the translated image.
