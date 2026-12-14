# Localizing a quotient density to recover a finite density

This argument reverses part of the passage to the row quotient by using
`integral_weighted_periodization` from `HermitianLevelApproximation`.
A separated row cutoff $W$ is a compactly supported continuous complex
function on adelic rows over $\mathbb Q$ whose nonzero locus meets each
rational translation orbit at most once. `IsSeparatedRowCutoff.periodization_eq`
says that where $W=1$, the periodization of $WK$ equals $K$. Only the term
indexed by zero can contribute there.

Suppose the level map on a product is given by joining a real tuple $p(t)$
and a finite tuple $q(x)$. The test is $f(t)w(x)$, where $f$ has integral
one and $w$ is a real continuous test of compact support. Assume the weighted
image modulo rational rows has a continuous density $D$ with respect to the
quotient Haar measure. Assume also that $W$ equals one at the level of
every point where the test is nonzero and that joining coordinates carries
the product of the two level Haar measures to the rectangle measure.

`IsSeparatedRowCutoff.finite_density` gives a continuous compactly supported
real density for the $w$-weighted image under $q$. Given a continuous real
weight $k$ on the finite levels, periodize $W$ times the pullback of $k$.
On the source this recovers the weight and the integral over the real factor
is one. On the quotient, unfolding gives the integral of $k$ against the
product of $W$ with the lift of $D$ in the joined coordinates.

`HasRealTestDensity.of_marginal` finishes the argument by integrating out
the real levels and taking the real part. Continuity follows from
`continuous_fiber_integral` with a constant family of measures. Projection
of the compact support bounds the support of the marginal. Fubini's theorem
and commutation of real part with the Bochner integral prove the test identity.
