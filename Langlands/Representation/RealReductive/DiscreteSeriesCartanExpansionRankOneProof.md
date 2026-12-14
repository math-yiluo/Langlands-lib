# The elliptic Cartan expansion in split rank at most one

`discreteSeriesCartanExpansionRankOne` proves the alternating
Weyl expansion on the ρ-cover for a discrete series or nondegenerate limit
modulo the split component when every θ-stable Cartan has split rank at
most one.

The proof introduces the rank bound and applies
`discreteSeriesCartanExpansion_of_cartanMoments`. The argument takes place
at the given elliptic Cartan, so it needs no further use of the bound.
`compactCentreDerivedProduct` gives the central product decomposition of
the identity component of `⁰G`. On the connected semisimple factor,
`hasBlattnerModels_of_fundamentalSeries` applied to
`compactCartanFundamentalSeries` supplies algebraic models for
regular parameters. `HasBlattnerModels.realize` uses square integrability
from strict coinvariant bounds, the Blattner trace formula and existence of
regular characters to realize those parameters by discrete series.

To see why these models suffice, take a nonzero compact-finite vector in
an irreducible discrete series. Its diagonal coefficient is cuspidal by
`discreteCoefficientCuspidality` and is nonzero at the identity.
`cuspidalRegularMomentReduction` applied to `cuspidalIdentityLimit` detects
a regular parameter with nonzero Cartan moment. The model at this parameter
has the same moment, so `discreteEllipticOrthogonality` identifies it with
the given discrete series up to equivalence.

The reduction lifts the resulting formula through the central product.
For a nondegenerate limit it uses the compact Cartan formulas for the
summands in the definition of the limit. In both cases the passage from
the identity component to the ambient Weyl sum allows disconnected `⁰G`.
