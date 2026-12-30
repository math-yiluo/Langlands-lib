# Orbital measures of real twisted points

`RealOrbitalMassStatement` concerns a connected reductive real group $G$,
an automorphism $\theta$ of finite geometric outer order and any real twisted
point $p$. Write $H$ for the real points of the algebraic identity component
of its twisted centralizer. For a Haar measure on $G(\mathbb R)$ and a
compatible `OrbitMeasure` on $H\backslash G(\mathbb R)$, write $d\dot x$
for the quotient measure. Its pushforward $\rho$ under
$$
Hx\longmapsto x^{-1}p\,\theta(x)
$$
is nonzero, finite on compact sets and invariant under twisted conjugation.
The quotient uses $H$ even when the full real centralizer is larger.

For a continuous unitary character $\omega$ trivial on $H$, put
$d(Hx)=\omega(x)f(x^{-1}p\,\theta(x))$. If $\omega$ is nontrivial on
$H$, `weightedOrbit` sets $d=0$. For every compact $L$ and continuous
complex function $f$ supported in $L$ with $|f|\le b$, the density is
integrable and satisfies
$$
\int |d|\,d\dot x\le \rho(L)b.
$$
This is a bound for a fixed orbit without a parabolic weight or discriminant.

The statement is derived from the Jordan decomposition and unipotent
orbital measure method in Arthur, *The local behaviour of weighted orbital
integrals*, pp. 244–247. In the real twisted case the unipotent orbit lies in
the connected centralizer of the semisimple part. Compact control modulo
that subgroup allows one to average its measure in the ambient group.
