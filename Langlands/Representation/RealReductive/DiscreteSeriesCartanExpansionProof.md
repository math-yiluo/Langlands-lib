# The elliptic Cartan expansion in arbitrary split rank

`discreteSeriesCartanExpansion` proves that the Weyl
denominator times the regular character of a discrete series or a
nondegenerate limit modulo the split component is a scalar multiple of
an alternating Weyl sum on the ρ-cover of the elliptic Cartan.

The proof supplies the inputs to
`discreteSeriesCartanExpansion_of_cartanMoments`. First,
`compactCentreDerivedProduct` decomposes the identity component of `⁰G`
as a central product. The discrete series argument on the connected
semisimple factor has two steps.

1. For a compact Cartan and Haar measure on that factor,
   `hasBlattnerModels_of_fundamentalSeries` applied to
   `compactCartanFundamentalSeries` gives algebraic models.
   `HasBlattnerModels.realize`
   gives a discrete series with the prescribed formula for each regular
   Harish-Chandra parameter. The realization uses
   `strictCoinvariantSquareIntegrability`, `blattnerCartanTrace` and
   `discreteSeriesRegularCharacter`.
2. Conversely, `discreteCoefficientCuspidality` gives a cusp form from
   a diagonal coefficient of a nonzero compact-finite vector of the given
   discrete series. Its value at the identity is nonzero. The cuspidal
   identity limit, through `cuspidalRegularMomentReduction`, gives a
   nonzero moment at some regular parameter. Equality of moments for the
   same character formula and `discreteEllipticOrthogonality` identify the
   given representation with the one realizing that parameter.

The reduction transfers the compact Cartan formula through the central
product and sums conjugate contributions to recover the ambient Weyl sum.
For limits, `NondegenerateLimitCartanExpansion` uses the formulas on the
summands of the restriction to the identity component and the local trace
calculation. Neither argument requires `⁰G` to be connected.
