# Basis expansions of mixed orbit derivatives

A lifted one-parameter subgroup agrees near time zero with an ordered
product of lifted one-parameter subgroups from a basis. The time
coordinates have derivatives at zero equal to the basis coordinates
of the original Lie direction. Exponential coordinates of the second
kind give the product in the base group. Local injectivity of the
cover gives the product identity near the identity on the cover.

`hasDerivAt_orbitProduct` differentiates the increment of a normed-space-valued
function along such a product in a topological group. Its proof telescopes the
increments in its individual time coordinates. A mean-value estimate
uses the continuity of the pointwise orbit derivative to control the
first-order error even when the initial point of the orbit varies.
For a mixed Schwartz word, `coverSchwartzOrbitDerivative_cons_basis`
identifies the derivative after prepending any Lie direction with a
finite sum of derivatives along the basis directions on the same side.
The coefficients are the real coordinates of the prepended direction.
This expansion supports the estimates for translated Schwartz derivatives
in the series argument of Bernstein and Krötz, *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, §12.1.5, Lemma 12.7.
