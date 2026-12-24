# Iterated orbital integration for two real blocks

Fix a first block $y$ with orbital measure $\mu$, and Haar measure $\eta$
on the unipotent radical for the ordered block sizes $(k,2)$. The internal
average `realPairAverage μ η F` at $w$ is
$$
\int_{G_y\backslash\mathrm{GL}_k(\mathbb R)}\int_U
 F\left(n^{-1}\operatorname{diag}(a^{-1}ya,w)n\right)\,d\eta(n)\,d\mu(a).
$$
Here $G_y$ denotes the centralizer in the first general linear group.

Suppose $d=\operatorname{diag}(y,v)$ is regular semisimple. For nonzero
regular invariant measures on the orbits of $d$ and $v$, there is a single
$b>0$ for which
$$
O_d(F)=b\,O_v(\texttt{realPairAverage}\;\mu\;\eta\;F)
$$
for every continuous $F$ invariant under orthogonal conjugation whose
restriction to the orbit has compact support on the quotient.

To justify Fubini, `integrable_realParabolicOrbit` pulls orbit integrability
back through the measure formula in `KPTraceParabolicChart`. Orthogonal
conjugation invariance removes dependence on the compact factor. Its Haar
measure is nonzero, so integrability passes to the other coordinates.
`integral_realPairAverage` applies `integral_realParabolicOrbit` with the
Levi product measure of `KPTracePairQuotient`. Integrating first over the
radical and transporting the resulting function through the product
homeomorphism allows Fubini with the orbit of $v$ on the outside. The
formula on representatives identifies the inner two integrals above.
