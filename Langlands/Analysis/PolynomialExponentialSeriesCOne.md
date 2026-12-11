# Continuous differentiability of multivariable polynomial-exponential sums

`polynomialExponentialSeriesCOne` applies to a series of complex
polynomial-exponential functions on a real coordinate space. Pointwise
absolute summability on an open set, a uniform polynomial degree bound,
and bounded imaginary frequencies imply continuous differentiability.
The Fréchet derivative is the sum of the Fréchet derivatives of the terms.

Around each point, take interpolation nodes in small open balls centered
at the corners of a box. For each frequency, choose the corner in the
direction of the signs of its real coordinates. The exponential at those
nodes dominates the exponential near the original point by a factor
that also bounds the linear growth of the frequency in the derivative.
Interpolation then bounds the derivative of each term by a fixed finite
sum of term norms at the nodes. This majorant is summable by hypothesis.
The theorem on differentiation of sums and uniform convergence of the
derivatives give the result.

The estimate uses the same combination of exponential decay and
interpolation as the one-dimensional differentiation result.
