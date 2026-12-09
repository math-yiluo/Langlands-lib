# The Mellin kernel at a complex place of the cover

The flat rank-one kernel evaluates the flat section at $W\widetilde{n(z)}g$, where
$W$ is a prescribed lift of the inserted Weyl element and $z$ is the complex root
coordinate. For an ordered pair of coordinates, the canonical upper transvection
lift agrees with the lift of a single-entry matrix in a standard block unipotent
radical. The equality follows by taking the $n$-th power of a lift of the parameter
divided by $n$.

The polar Iwasawa factorization of `KPComplexPolarIwasawa` yields a lift $L$ of the
signed unitary chart. Coordinate insertion preserves unitarity because it preserves
conjugate transpose and matrix multiplication. Thus at evaluation points $g$ over
the standard adelic compact subgroup, the height character at $L(t,\theta)g$ equals
one, and the flat section there equals its base section $\phi$.

The left inducing law removes the upper transvection and reduces the diagonal
weight to the positive coroot exponent $\alpha$ of `KPArchimedeanCorootWeights`.
The coroot radius is $\sqrt{1+s^2}$ at polar radius $s$, so the weight is
$(1+s^2)^{\alpha/2}$. With $u=-\alpha/2-1$ this gives `HasPolarAmplitude` with
$B(t,\theta)=\phi(L(t,\theta)g)$ for every parameter of the flat family.

The kernel is continuous for a continuous base section. If the section is also
archimedean smooth, its amplitude on the lifted chart is smooth on
$(-1,1)\times\mathbb R$. For each $N\geq 0$, `exists_kpComplexRankOneNumerators` applies
`polarAmplitudeNumerator` to this amplitude. The numerator is holomorphic where
$\operatorname{Re}(2u)>-(N+1)$, and for $\operatorname{Re}u>0$ it agrees with the
rank-one integral multiplied by $\prod_{j=0}^N(2u+j)$.
