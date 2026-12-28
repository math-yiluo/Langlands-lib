# Logarithmic discriminant integrability from the orbital bound

`DiscriminantIntegrabilityReductionStatement` is the implication
from [the bound for normalized orbital integrals on one Cartan](OrbitalBound.md)
to [both logarithmic discriminant estimates](DiscriminantIntegrability.md).
The premise and conclusion use the same universe for the field. They retain the
characteristic-zero nonarchimedean local field and connected reductive group
hypotheses of the two propositions.

The reduction comes from the normalization in the [Weyl formula](Weyl.md).
Write \(D(X)\) for the Lie algebra discriminant and
\(\delta(X)=|D(X)|^{1/2}\). On the regular semisimple locus the Weyl integrand
contains \(\delta(X)J_G(X,f)\) times a measure normalization factor.
Multiplication by the ambient weight
\(\max(1,-\log|D(X)|)^n/\delta(X)\) cancels this \(\delta(X)\).
An orbital bound therefore leaves the logarithmic power on compact subsets
of the Cartan, where one can use polynomial integrability.
To apply the Weyl formula before knowing integrability, one can truncate
the multiplier on its sublevel sets. The conclusion includes the zero
extensions for all \(n\geq 0\) and arbitrary additive Haar measures.

This module states the reduction. The orbital bound is its hypothesis.
