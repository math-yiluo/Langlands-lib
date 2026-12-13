# Orbital convergence and compact Cartan regularity

`invariantIntegralAnalyticInputs` supplies three premises of the regularity and smooth
extension reductions. The two arguments below are independent.

For an arbitrary regular orbit, `regularOrbitalConstantTerm` reduces the integral of a
nonnegative test to an elliptic orbit in a Levi subgroup. The elliptic tempered bound
implies integrability of an elliptic orbital weight. Continuity of the constant term then
gives the regular tempered bound by `regularOrbitalIntegralTemperedReduction`. The smoothed
cutoffs and Fatou argument in `regularOrbitalWeightIntegrableReduction` turn that bound
into integrability along the orbit of a spherical weight with a suitable exponent.
This uses parabolic descent as in Wallach, *Real Reductive Groups I* (1988), pp. 243–245,
and the convolution method of Harish-Chandra, *Discrete Series for Semisimple Lie Groups II*
(1966), Theorem 4, pp. 30–31.

For the compact Cartan, `compactCartanTestEstimateReduction` combines the integral and
radial derivative bounds on compact tests. `compactCartanInvariantIntegralOfTestEstimate`
passes the bounds and the smooth extension to Schwartz functions by approximation. Finally
`parametricCompactCartanInvariantIntegralOfConstant` gives the smooth family version.
See Wallach, §§7.4.5–6, pp. 246–247, for the compact Cartan estimates.
