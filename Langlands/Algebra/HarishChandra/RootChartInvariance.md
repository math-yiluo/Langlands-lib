# Infinitesimal invariance from a Cartan chart

Over the full root localization, the generic arc multiplies the root
coordinates by the formal parameter and keeps the Cartan coordinates fixed.
Polynomial evaluation on this arc is injective. It factors through ordinary
polynomials in the arc parameter, whose specialization at one recovers the
injective localization map.

Work over dual numbers and deform the arc in the direction of the adjoint
vector field of \(x\), multiplied by \(\varepsilon t\). On polynomial
generators the deformed evaluation agrees with the original evaluation plus
\(\varepsilon t\) times evaluation of the adjoint derivative. Leibniz's rule and
\(\varepsilon^2=0\) extend the comparison to all polynomials. The conjugation
identity in `RootChartConjugation` makes the derivative term vanish for the
polynomial reconstructed from the chart. The dual-number components of its
successive coefficients and injectivity of arc evaluation give the desired
infinitesimal invariance.

The constant term of the chart identity compares the two polynomials after
setting the root coordinates to zero. Injectivity of localization descends this
identity to the original polynomial ring, so it holds on every Cartan point.
