# Absolute bounds for semisimple real twisted orbital integrals

`RealSemisimpleEstimateStatement` gives compact support estimates for the
Levi orbital distribution and the ambient equisingular integrand of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
II.1.2, pp. 185–186, and V.1.3, p. 474. The ambient estimate is for the
integrand before multiplication by the fixed square root of the discriminant.

Fix the real weighted orbital coordinates and a Levi point $p$. In the
Levi assume $p$ is twisted semisimple. For the ambient assertion assume
that the embedded point is twisted semisimple and that the neutral
algebraic centralizers agree under the Levi embedding. In this case the
ambient orbit map with the transported Levi denominator is proper.

In each setting take any measure finite on compact sets on the indicated
left quotient, in particular a compatible Weil measure. Its image under
the orbit map is finite on compact sets. For every continuous complex
character into $\mathbb C^\times$ and every compact set $K$, there is a
constant $c\geq 0$ such that for every continuous test $f$ supported in $K$
with $|f|\leq b$ the density $d_f$ is integrable and
$$
\int |d_f(q)|\,dq\leq c b.
$$
The density in the Levi is `weightedOrbit`, while in the ambient group
it includes the initial Levi hull volume via `equisingularDensity`.
Both conventions give zero for a character nontrivial on the neutral
denominator. No unitarity is required.

These estimates follow from compactness of the inverse image of $K$
and continuity of the coefficient on the quotient. They concern the
fixed point and give no uniformity as the point varies.
