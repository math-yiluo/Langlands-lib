# Lifting a test while preserving its finite factor

Fix a finite place $v$. The determinant norm gives a parameter on the lifted
split centre, but multiplying by a cutoff in that norm can change the dependence
of a test on the $v$-coordinate. The following construction separates those two
variables for use with the supercuspidal factor condition in `KPTraceCoverProjection`.

For an adelic matrix $g$, let $i_v$ insert a matrix at $v$ and put identities
elsewhere. With $N$ denoting determinant norm, `kpTraceAwayNorm` is the continuous
homomorphism
\[
  \delta_v(g)=N(g)/N(i_v(g_v)).
\]
The matrix $g i_v(g_v)^{-1}$ is determined by the coordinates outside $v$,
so the same holds for $\delta_v$ (`kpTraceAwayNorm_eq`). On the split scalar
section it equals the section parameter because the finite coordinates are trivial.

Write $P$ for the covering projection and $q$ for the quotient by the lifted
split centre. Given a function $f$ on the quotient and a weight $\varphi$ on the
positive reals, `kpTraceAwayLift` is
\[
  k(x)=\varphi(\delta_v(P(x)))f(q(x)).
\]
`HasCoverFactor.awayLift` proves that every specified local factor at $v$ of
$f\circ q$ is also a factor of $k$. The weight changes only the scalar multiplying
that factor.

For positive rank and coefficient group killed by the covering degree,
`kpTraceAwayLift_spec` takes continuous compactly supported $f$ and $\varphi$,
with the latter of integral one for the chosen Haar measure. The pair
$(\delta_v\circ P,q)$ gives a homeomorphism onto the product by
`exists_kpTraceSplitEquiv`. The inverse image of the product of the two compact
supports bounds the support of $k$. Continuity follows by composition. Averaging
$k$ along the lifted split centre gives $f$ by translation invariance of Haar
measure, as expressed by `kpTraceIsSplitAverage`.
