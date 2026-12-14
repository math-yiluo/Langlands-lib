# Continuing numerator germs in a wall chart

This gives a local continuation step for the wall comparison in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. It follows from uniqueness of grouped exponential coefficients and the root criterion for regularity.

Fix a Cartan element $b$, possibly singular. `HasBasedCartanExpansion` describes the germ at a displacement $x$ of the denominator times the character in coordinates based at $b$. For a numerator expansion based at $b\exp x$ with coefficients $c_i$, the coefficients in the fixed coordinates are
$$
  e^{\rho(x)}c_i/e^{\Lambda_i(x)}.
$$
`HasCartanSliceNumerator.based` proves the formula by translation and the exponential addition law.

If numerator germs exist at every regular displacement with the same family of exponents, the fixed-coordinate germ continues along any preconnected set of regular displacements. Indeed, the coefficients grouped by equal exponents stay constant, and hence so does the formula. Finally, in a wall chart, a sufficiently small ball intersected with the positive normal half-space is convex and has regular image. Every sufficiently small positive point on the normal is in this image. Continuing from such a point gives the numerator formula for all sufficiently small displacements with positive normal coordinate.
