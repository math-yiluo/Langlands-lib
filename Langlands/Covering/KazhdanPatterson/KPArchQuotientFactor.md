# Removing a left subgroup factor from a Haar integral

Suppose a Haar measure on $G$ is $d$ times the image of $d\eta(y)\,d\tau(h)$ under $(y,h)\mapsto h s(y)$, where $\tau$ is bi-invariant Haar measure on a closed subgroup $H$. The measure `quotientFactors` is the image of $\eta$ on $H\backslash G$ under $y\mapsto Hs(y)$. This construction allows redundant coordinates, as occur when the compact factor in a triangular decomposition intersects the triangular subgroup.

`quotientFactors_compatible` identifies the compatible quotient measure with $d$ times this image. The proof applies the normalizing function formula of `QuotientNormalizingFunction` to a nonnegative measurable function on the quotient. In the product integral the function is constant along each $H$ fiber, and the normalizing function integrates to one there. Testing indicators gives equality of measures.

For a bi-invariant ambient Haar measure and regular subgroup Haar measure, `quotientFactors_invariant` gives proportionality for every regular right invariant quotient measure. This follows by applying `QuotientMeasureExistence` and `QuotientInvariantComparison` to the compatible measure and treating the zero measure separately. The scalar is an extended nonnegative real. These are internal consequences of the quotient integration results for use in orbital integrals.
