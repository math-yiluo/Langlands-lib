# Rational support for a pair of adelic tests

`kpTracePowerSupport_pair` proves `KPTracePowerSupportStatement`. Write $H$
for the determinant norm-one group and let $p:M\to H$ be a continuous
surjective homomorphism with a lift of the rational points. Take compactly
supported functions $F$ on $H$ and $Y$ on $M$. At a finite place $w$ suppose
that $g_w^n$ is regular semisimple wherever $F(g)\ne0$, and $p(y)_w$ is
regular semisimple wherever $Y(y)\ne0$.

Given a finite trace place $v$, one can choose a single local removal set $U$
there. Restrict the nonzero loci further by requiring $g_v^n\notin U$ and
$p(y)_v\notin U$ respectively. For any functions with these restricted
nonzero loci, a rational conjugacy class meeting the linear test up to central
translation has regular elliptic $n$-th power. On the covering side the
rational class itself must be regular elliptic. The conditions on classes are
expressed by `kpTracePowerSupport` with exponents $n$ and $1$.

## Proof and central averages

The construction applies `kpTraceCompactRemoval` to the union of two compact
sets in the adelic general linear group, the image of the topological support
of $F$ under the power map and the projection of the topological support of
$Y$. A central multiplier projects to a central element by surjectivity and
thus to an adelic scalar by `kpTrace_normOne_center_scalar`. It commutes
with the conjugate of the rational matrix, so taking powers leaves a scalar
translate of a conjugate of the corresponding rational power. The regularity
at $w$ and the removal at $v$ give the conclusion.

The lemmas `kpTracePowerSupport.cut`, `full_zero` and `orbital_zero` make
this condition usable in the trace formula. A regular elliptic power forces
the original matrix to be regular elliptic. The cutoff central average thus
has regular elliptic rational support. On an orbit with nonelliptic or
singular power, every central translate is zero, so the full central average
and its orbital integral are zero.
