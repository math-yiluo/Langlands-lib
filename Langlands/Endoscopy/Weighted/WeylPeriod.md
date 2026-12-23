# A character test for the centralizer of a reflection

This gives a local test for the Weyl comparison of the torus pairings
in Mœglin–Waldspurger I.6.3(13), as used in the descent problem of
Waldspurger §5.4, pp. 154–155. The test follows from the
[reflection norm identities](WeylLocalCup.md).

For a reflection $s$ acting trivially on the coefficient group, let
$P=c(s,s)c(1,1)$ be the period of the cup boundary. Assume the geometric
cycle has trivial cochain at $s$, its point is $v\,s(v)$, and its
cochain at each $g$ commuting with $s$ is $u\,s(u)$, where $u$ can
depend on $g$. `PeriodNorm` with character $P$ only requires
$$P(d u)=P(g(v)/v).$$
Under this hypothesis `PeriodNorm.localLift` gives the lift with scalar
$P(v)^{-1}$. The square uses $s$-invariance of $P$. In the commutation
relation the cochain norm contributes $P(d u)^{-1}$, so the displayed
equality suffices to apply the quotient formula for $c(g,s)/c(s,g)$.

For the [logarithmic cup](TorusLogCup.md) one can test this equation
with a single logarithm $l$ of the dual cochain at $s$. The character
is evaluation by the period $l\,s(l)$. Indeed both terms involving
the logarithm at the identity cancel in `log_period`. Changing the
logarithm elsewhere leaves this formula unchanged. For a different
choice at $s$, `PeriodNorm.of_log` transports the lift by the change of
cup coboundary. `PeriodCriterion.localLift` also allows independent
changes of the two representatives by boundaries when the exponential
on cochains is surjective.

`NormKernel.exists_periodNorm` gives a sufficient subgroup test. Place
the point and centralizer cochains in subgroups compatible with $d$,
with the point subgroup stable under the centralizer and killed by the
character. Triviality at $s$ makes the point and centralizer cochains
$s$-fixed by the two cycle equations. If the norm covers the fixed part
inside each subgroup, take any such lifts. Both character values are
then one.
