# An ordinary orbital row along a contracting ray

`OrdinaryRayRowsStatement` supplies the ordinary group evaluation used in
[PrincipalRayStatement](PrincipalRay.md). Fix a Lie orbital row $A$ in a
space $X$ of dimension $d+r$ over a nonarchimedean local field. Give $X$
its module topology and a continuous $H$-action commuting with scalars. The Lie
and group quotient measures are normalized against the same Haar measure
on the locally compact second countable Hausdorff group $H$.
Let $e$ be a [conjugacy chart](OrdinaryRows.md) around zero. Write $T$ for
the transfer data with identity twist and $t_l$ for a sequence of nonzero
scalars tending to zero.

For all sufficiently large $l$, assume a bijection from the terms $j$ of
$A$ to the representatives at the group index $\gamma_l$. For each pair,
write $x_j$ for the Lie point, $w_j$ for its weight and $y$ for the group
representative. Require $p^{-1}yp=e(t_l^2 x_j)$ for some $p$ satisfying
`OrdinaryWeight`. This condition uses the [two local masses](OrdinaryVolume.md)
$a\ne 0$ and $b$ of the Lie stabilizer and the transported centralizer,
respectively, in some common coordinates $C:V\to X$. The space $V$ is
locally compact, totally disconnected and Hausdorff, with a chosen zero
and a measurable structure. Its reference measure must be positive on
nonempty open sets and finite on compacts. The required identity is
$$T.\mathrm{factor}(\gamma_l,y)\,a=|t_l|_F^d w_j b.$$
The coordinate space and reference measure may vary with the pair and
with $l$. The absolute value is the Haar modulus.

For each fixed Schwartz–Bruhat test $\varphi$ on $X$ and all sufficiently
large $l$, the ordinary weighted orbital sum on the group at $\gamma_l$
evaluated on the chart transport of `regularDilation` of degree $d$ by
$t_l$ equals $|t_l|_F^{-2r} A.\mathrm{value}(\varphi)$. The threshold can
depend on the support of the test. The statement assumes the matching of
classes and the weight identity independently of the tests.
