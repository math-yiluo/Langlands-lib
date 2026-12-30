# Clopen neighborhoods of the singular locus

For the invariant coefficient $f$ of `AdjointOverlapDirection`, a compact
open additive subgroup $M$ of the rational Lie algebra and a nonzero $a$
with $\lVert a\rVert<1$, define
$$
 E_n=\{z:\exists v\in M,\ f(z+a^nv)=0\}.
$$
`mem_tube_add` expresses invariance by $a^nM$ using addition and subtraction
of witnesses. Since $a^nM$ is a neighborhood of zero, membership is locally
constant. Explicitly, for $y$ close to $z$, the vector $a^{-n}(y-z)$ lies
in $M$. This proves `clopen_tube`.

## Why this coefficient suffices

`regular_of_coeff` uses `RegularGeneric.exists_maximalTorus_of_coeff_ne_zero`.
If $f(z)\ne0$, a maximal torus containing $z$ in its Lie algebra has this Lie
algebra equal to both the kernel and the generalized kernel of
$\operatorname{ad}z$. Their equality implies nonvanishing of the Lie
discriminant. The kernel equality also excludes vanishing root values over
the separable closure, so `RegularCartan.centralizer_eq` supplies the
centralizer condition in `Regular`. Thus $E_n$ contains every nonregular
point by taking $v=0$.

In any linear coordinates $e$, `coeff_polynomial` expresses $f(z)$ as
$P(ez)$, where $P$ is homogeneous of degree $\dim V-i$. Here $i$ is the
chosen coefficient index. Its upper bound follows from the dimension of a
generalized eigenspace. Homogeneity and evaluation follow from the
polynomial characteristic polynomial of the linear map $z\mapsto\operatorname{ad}z$.

## Quantitative shrinking

`divided_difference` proves by polynomial induction that there is a continuous
$D$ such that
$$P(x+ty)-P(x)=t D(t,x,y).$$
The constant case has $D=0$ and addition preserves the identity. For a
product $P X_i$ use $D(t,x,y)(x_i+t y_i)+P(x)y_i$. This construction is
valid at $t=0$ as well.

For $z$ in a compact set $B$ and $v\in M$, the triples $(a^n,ez,ev)$ lie in
the compact product of the unit ball, $e(B)$ and $e(M)$. Choose $C>0$
bounding the norm of $D$ on that product. For $z\in E_n\cap B$ one may
choose $v$ so the first term of the difference vanishes. Hence `tube_bound`
gives $\lVert f(z)\rVert\le C\lVert a\rVert^n$ uniformly on $E_n\cap B$.
