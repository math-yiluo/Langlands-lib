# Haar measure in left translates of product exponential charts

`productExponentialHaarBound` proves `ProductExponentialHaarBoundStatement`.
Transport Haar measure to the image of the group in the units of the
ambient algebra by the topological group isomorphism `rangeEquiv`.
By `rangeEquiv_prodExpG`, product coordinates there correspond to
`prodExpG` on the original group. This gives continuity, and the zero
parameter maps to the identity.

The theorem `exists_prodExp_measure_real` gives openness of the images
of open subsets of a sufficiently small ball. Intersect any neighborhood
of zero with that ball, take a smaller open neighborhood and transport its
open image back to the group. Left translation carries this open set to
a neighborhood of the translating element.

By `exists_isChartDensity_prodExp` the product map has a left inverse
on a small ball and pulls Haar measure back there to a continuous density
$\rho$ positive at zero. Restrict to the neighborhood in this ball where
$\rho<\rho(0)+1$. The left inverse supplies injectivity on every measurable
subset of this neighborhood, so the integral of the density computes its
image measure. Bounding the integrand by $K=\rho(0)+1$ proves the estimate.
Left invariance preserves it under all translations.
