# Projecting the unmodified heights

`Langlands.Endoscopy.Weighted.Unramified.intermediateExpansion` proves
[`IntermediateExpansionStatement`](OrbitIntegrability.md). It converts
coordinates of the modified heights on one orbit chart into logarithmic
expansions for the unmodified weights of all intermediate Levis.

For an intermediate center $L$, `mem_leviSpaces_iff` gives $L\le a$ and
`IsLeviSpace Φ L`. Let $\pi:a\to L$ be orthogonal projection. For each
chamber $Q$ of $L$ take a regular point $h$ defining it. Since $h\in a$,
`exists_parabolic_posSet_subset` gives a chamber $P(Q)$ of $a$ containing
all the roots positive at $h$. The choices in `lift_chambers` are made
before the heights are specified. For any compatible heights, `HeightsUnder`
then gives $G_Q=\pi H_{P(Q)}$.

Fix $b$ and write $t=\mathrm{parameters}(\chi,c,b)$. Let $\delta_P$ be
the vector subtracted from $H_P$ in [`modified`](RootWeight.md), the sum
of $t_i/2$ times the restrictions of the signed roots selected by $P$.
Adding it back and projecting yields

$$
 G_Q = \pi z + \pi\delta_{P(Q)} +
             \sum_\omega \log(v_\omega)\,\pi Y_{P(Q),\omega},
 \qquad v_\omega=\mathrm{values}(b,x,n)_\omega.
$$

The translation $\pi z$ is common to all chambers. The correction
$\pi\delta_{P(Q)}$ depends on the chamber and $b$ alone. In
`projected_expansion` the extra index `none` has vector
$\pi\delta_{P(Q)}$ and argument $\exp(1)$, whose logarithm is one.
The `some` indices use the projected vectors and the original arguments.
Positivity of $-G$ gives the family condition by `isFamily_heightFamily`.
Thus [`ChamberWeight.logExpansion`](ChamberWeightProof.md) applies with
this enlarged index set. Its coefficients work for all the specializations
of $v,G,z$ at the chosen $b$. The product length is exactly
$\dim\mathrm{relativeSpace}(\Phi,L)$, with one empty tuple in dimension
zero. Applying the formula on the nonzero test locus proves
`intermediateExpansion` without a characteristic-zero assumption.
