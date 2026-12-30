# The outer reflection on a summand of a refined induction

`ArthurOuterStatement` states a comparison used in induction in stages.
Write $X$ for an Arthur model of the refined induction with self-operator $a$
and $Y$ for a model on a summand of the coarser induction with operator $b$.
For a linear map $i$ from the second space to the first, `ArthurAction.Refines`
implies
\[
                 a(i f) = i(b f).
\]
Injectivity of $i$ is unnecessary for this equality.

The hypotheses specify a common compact picture by inclusion of the compact
subgroups, nested parabolics with compatible height directions, and inclusion
of the coarser radical into the finer one inducing the map of Weyl quotients.
The inverse representatives differ on the left by a specified element $p$ of
the finer parabolic. `MatchesWeyl` compares the transported quotient measures,
requires overlapping convergence regions and matches the factors including
the constants up to an entire multiplier equal to one at zero. The coarser
measure must also satisfy `ArthurSection.Stable` for compact Levi averaging.

The input sections are compared pointwise by a linear map $e$ of inducing
spaces. The finer extension after the covariance correction by $p$ agrees on
$e$ with the coarser extension followed by $e$. These conditions arise by
evaluating an induction in stages on its inner variable. They allow comparison
of the normalized integrals after a constant shift in height, whose exponential
has value one at zero. No smoothness of the pullback of a test functional along
$e$ is assumed. This file states the comparison conditional on those data.
