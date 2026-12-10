# Proof of the orbital-density reduction in split rank at most one

`discreteSeriesCoefficientOrbitalDensityRankOneReduction` proves
`DiscreteSeriesCoefficientOrbitalDensityRankOneReductionStatement`.
Apply `TemperedOrbitalSeparationRankOneStatement` to the given
`HasSplitRankAtMostOne` proof, and use the resulting separation
statement on the same group with S6.7 and the integrability clause
of S13.2 in
`discreteSeriesCoefficientOrbitalDensity_of_temperedOrbitalSeparation`.
The reduction retains the discrete-series package statements S13.1
and S13.3 as premises.

The rank restriction enters through the separation premise, whose
Schwartz-space conclusion corresponds to Arthur, *Harmonic analysis of
invariant distributions* (1978), Theorem 2 and Corollary (a), p. 388.
