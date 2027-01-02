# Testing a rank-one quotient at a fixed normal phase

The module supplies two criteria for turning a `PhaseQuotient` into a
`TorusUnit`. It first cancels common roots of the numerator $p$ and
denominator $q$ by induction on the degree of $q$. All cancelled factors
are nonzero on the phases of $S$. Polynomial evaluation in one phase
and multiplication of Laurent presentations use finite Laurent expansions.

For `PhaseQuotient.of_transverse`, the same quotient also equals $a/b$
for two transverse factors. The identity $p b=q a$ extends by continuity
from the dense set to the entire torus. For every prescribed torus point,
translate along the wall so $a,b$ are simultaneously nonzero. The normal
phase is unchanged. A zero of either $p$ or $q$ there would then be a
common root, so both give nowhere zero Laurent factors.

For `PhaseQuotient.clear`, suppose instead that $f=p/q$ has constant
phase $k$ and $1\le M |f a/b|$ for transverse factors $a,b$. The inequality
$|q b|\le M |p a|$ extends to the whole torus. Translation to a point
with $b\ne 0$ now excludes roots of $p$. If the frequency is zero the
quotient is already constant and nonzero. Otherwise the phase covers
the full unit circle. The identity $q k |p|=p |q|$ extends there by
density, so $p/(k|p|)$ is a continuous nowhere zero phase for $q$.
Applying `circleSquare` gives $q=d^2 u$ with $u$ nowhere zero on the
circle. Thus $d^2 f=p/u$ is a torus unit on $S$, and $d$ cannot vanish
on the phases of $S$.
