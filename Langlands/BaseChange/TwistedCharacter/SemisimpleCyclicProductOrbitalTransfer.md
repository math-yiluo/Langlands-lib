# Orbital transfer in cyclic product coordinates at semisimple norms

A semisimple matrix over a characteristic-zero field has separable minimal
polynomial. This gives a closed ordinary conjugacy class for the cyclic norm.
The cyclic norm lemma identifies the twisted class with its inverse image, so
the twisted orbit map from the stabilizer quotient is a closed embedding.

`cyclicProductFieldTest` first expresses a Schwartz–Bruhat function in cyclic
product coordinates and then integrates along the fibers of the ordered
product. The test depends only on the chart test and the Haar measure `μ` of
the field group, so it is uniform in the orbit point.

`exists_cyclicProductFieldQuotient` assumes three normalizations:

- the cyclic product coordinates `κ` carry the ambient chart measure `μE` to
  the product of `m + 1` copies of the field Haar measure `μ` (hypothesis `hκ`);
- `μC` is a right-invariant Haar measure on the stabilizer of `δ`;
- the quotient measure `νC` is compatible with `μE` and `μC` (hypothesis `hC`).

It transports `μC` to the field stabilizer of the ordered product `y` along
`cyclicProductCentralizerEquiv` and gives a quotient measure `νZ` compatible
with `μ` and this pushforward. When the field cyclic norm of `y` is
semisimple, the twisted orbital integral of the chart test at `δ` for `νC`
equals the twisted orbital integral of `cyclicProductFieldTest` at `y` for
`νZ`.

The ambient normalization `hκ` cannot be dropped. Scaling `μE` while keeping
`μ` and `μC` fixed scales `νC` and so scales the left-hand side, but leaves the
right-hand side unchanged. The comparison uses
`cyclicProductOrbitalIntegral_eq_splitFiberIntegral` with the closed orbit
embedding.
