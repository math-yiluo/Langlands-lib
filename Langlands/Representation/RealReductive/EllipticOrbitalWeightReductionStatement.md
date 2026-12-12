# Reduction to a uniform seminorm bound

`Langlands.RealReductive.EllipticOrbitalWeightReductionStatement R` is the
implication from `EllipticOrbitalTemperedStatement R` to
`EllipticOrbitalWeightStatement R`. The hypothesis gives one finite list of
Schwartz seminorms for nonnegative compactly supported real tests. For each
compact subset of the elliptic regular locus in the zero group it bounds all
these conjugation integrals by a common multiple of the sum of the seminorms.
The conclusion consists of integrability and compact bounds for one spherical
weight, and continuity of the conjugation integrals of continuous complex
functions with finite order-zero Schwartz seminorms at all nonnegative powers.

This is an internal reduction. The construction of smooth majorants in
`SphericalXiWeightMajorants` suggests choosing the decay exponent from the
finite list and applying monotone convergence. Once the weight integrals are
bounded, one further power of decay controls the integral outside a length
sublevel set. The length comparison for compact centralizers relates this
tail to a truncation in the integration variable. This file states the implication.
