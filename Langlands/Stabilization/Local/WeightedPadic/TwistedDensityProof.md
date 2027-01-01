# Density of regular twisted orbital integrals

Let `M` be a source space over a nonarchimedean local field of characteristic
zero and assume `AdmissibleCharacter M`. If a Schwartz–Bruhat function has
zero full orbital integral at every regular point, `twistedDensity` shows
that every distribution with the prescribed twisted covariance vanishes
on it. The covariance factor for pullback by \(y\mapsto x y\theta(x)^{-1}\)
is \(\omega(x)\).

The proof applies `twistedDensity_of_singular` to `twistedSingularOrbital`.
The reduction first uses `TraceCriterion.normalized_zero_iff` to place
the function in the normalized regular kernel. For every point whose
centralizer lies in the kernel of \(\omega\), it needs a convergent orbital
integral vanishing on this function. The regular case uses the orbital
measure for the neutral normalization. At a point without a regular model,
`twistedSingularOrbital` supplies the measure, integrability for all tests,
and vanishing on the normalized kernel. The all-orbit density theorem
`twistedOrbitalDensity` then gives the asserted distributional vanishing.

For `trace_eq_zero_of_normalized_eq_zero`, the hypothesis already uses
the normalized integrals. The lemma `trace_eq_zero_of_singular` converts
their vanishing to vanishing of the full integrals and applies density
to the tempered trace using `TemperedOmega.trace_pullback`. This proves
the forward kernel implication of `TemperedTraceStatement`.
