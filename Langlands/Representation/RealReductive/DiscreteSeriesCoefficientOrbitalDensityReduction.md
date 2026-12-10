# Proof of the orbital-density reduction for discrete-series coefficients

`discreteSeriesCoefficientOrbitalDensityReduction` proves
`DiscreteSeriesCoefficientOrbitalDensityReductionStatement` by
applying
`discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation`
with coefficient decay, character pairing, and tempered orbital
separation. The implication retains S13.1 and S13.3 as premises of
the discrete-series package. The vanishing conclusion uses the
integrability clause of S13.2 together with S6.7 and S14.9.

Arthur, *Harmonic analysis of invariant distributions* (1978),
Theorem 2 and Corollary (a), p. 388, gives the separation input.
Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), Lemma 65 and Corollary 1, p. 77, gives the estimates
underlying S6.7 in the semisimple setting.
