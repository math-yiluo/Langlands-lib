# Spherical vectors survive in the rank-two Borel quotient

`RankTwoSphericalJacquetInjection` concerns a central cocycle cover of
$\mathrm{GL}_2(F)$ by $\mu_n(F)$ over a nonarchimedean local field, with
$n$ nonzero in $F$. Suppose `D` is a normalized integral splitting
(`IsKPNormalizedIntegralSplitData`). For every smooth complex representation
$\rho$ the quotient by the lifted upper unipotent radical is injective on
the fixed space of $K=D.\mathrm{lift.range}$.

This is an internal local criterion for applying
`exists_rankTwo_principal_embedding` to spherical irreducibles. It uses
compact averaging and the lifted Bruhat calculation in `KPSphericalRankOne`.

## Proof

`rankTwo_spherical_jacquet_ne_zero` considers a nonzero fixed vector $x$
whose Jacquet class vanishes. The radical is a limit of compact subgroups.
The finitely many relations expressing vanishing therefore lie in one
compact subgroup, whose average kills $x$. Its orbit is finite by smoothness.
Writing $N(c)$ for the canonical upper transvection lift, we get a finite
list $c_i$ with $\sum_i\rho(N(c_i))x=0$ and at least one summand equal to $x$.

Let $A$ be averaging over $K$, write $v$ for the multiplicative valuation,
and take a lift $t$ of $\operatorname{diag}(a,b)$ such that $v(b/a)\ge 1$
and $A\rho(t)x\ne0$. Initially take $t=1$. Applying $A\rho(t)$ to the sum
produces a nonzero term different from $A\rho(t)x$, since positive integer
multiples of that vector are nonzero. Its parameter $c$ satisfies
$v(c)>v(b/a)$, since otherwise conjugating $N(c)$ by $t$ gives an integral
lift and the term equals $A\rho(t)x$.

By `next_diagonal`, $tN(c)$ lies in $KsK$ for a lift $s$ of
$\operatorname{diag}(-b/c,ac)$. Indeed, move a lifted swap past $t$ and
apply `inv_mul_kpTransvectionLift_eq`. The right lower factor is integral
since $v(c)>1$, and the left upper factor becomes integral after conjugation
by the swapped diagonal since $v(b/(ac))<1$. This calculation absorbs the
central ambiguity in the choice of $s$. Thus $A\rho(s)x\ne0$ and the new
ratio has valuation $v(c)^2/v(b/a)>v(c)$. Iterating the sum argument once
from a maximal eligible $v(c_i)$ contradicts maximality.

`rankTwo_spherical_jacquet_injection` applies this nonvanishing to the
difference of two fixed vectors with equal image.
