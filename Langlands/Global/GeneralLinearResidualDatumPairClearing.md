# Clearing one possible pole on the right half-plane

`HasPairClearing f cond` asks for a function $R$ analytic at each point
of $\Re z\ge 0$ with polynomial growth in $|\Im z|$ on every closed
strip $0\le\Re z\le T$. On some sufficiently far right half-plane,
$R(z)=(z-1)f(z)$ if `cond` holds, and $R(z)=f(z)$ otherwise. For a
pair of cuspidal labels the intended condition is equality. This distinction
keeps the clearing polynomial for a permutation supported on its inversions
of equal labels.

`HasPairClearing.of_quotient` derives this property from
`IsBoundedContourContinuation f M cond σ`, `HasRightQuotientContinuation f`
and continuity of $f$ on some right half-plane. The proof applies
`IsBoundedContourContinuation.numerator_growth_of_quotient` on a wider
strip, with right edge $\max(T,\sigma+1)$. The analytic numerator given
by `HasRightHalfPlanePoleProfile.analyticAt_numerator` works when the
condition holds.

When the condition fails, the order of $M$ at $1$ is nonnegative too.
Take its meromorphic normal form. Outside the closed unit disc about $1$
this divides the preceding numerator by a factor of modulus at least one.
On the intersection of that disc with the closed right half-plane, continuity
and compactness give a constant bound. In both cases continuity of $f$ and
uniqueness of the punctured limit identify the values of the normal form
with $f$ where the initial half-planes overlap.
