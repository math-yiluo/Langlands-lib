# Weighted chart profiles in compact jet norms

`kpWeightedChartJetAmplitude` collects the derivatives through a prescribed
order in the right translation variable of a smooth amplitude whose slices
have fixed compact support. The norm on this jet controls the suprema of
these derivatives. If the amplitude is holomorphic in the spectral variable
at every point of the right chart, the jet is holomorphic in that variable.
The proof first uses smoothness of compact slices to take a real Fréchet
derivative. Its values under point evaluation agree with the corresponding
complex derivatives. Since point evaluations separate the supported jets,
the real derivative is complex-linear.

`continuousOn_of_kpWeightedChartJetProfiles` starts with a family of
compactly supported jets having meromorphic point evaluations. On an open
convergence patch the evaluations agree with a finite linear combination
of weighted chart integrals. The scalar coefficients may depend on the
spectral parameter. Each integral with its jet-valued amplitude has a
holomorphic numerator on the parameter ball by `KPWeightedChartContinuation`.
On the convergence patch the clearing multipliers are nonzero, so the
evaluations lie in the span of the numerator evaluations.

The proof applies `FiniteProfileContinuation` to obtain a common clearing
factor from an evaluation minor. `BanachCircleDivision` removes this factor
on the open subset where the point evaluations are holomorphic, yielding
continuity in the compact jet norm on that subset.
