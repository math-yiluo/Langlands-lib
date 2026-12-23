# Transferring the degree −1 Tate cochain

This is an elementary cochain calculation for the normalization in
[AdelicTorusDuality](AdelicTorusDuality.md). It is useful when one has a
local fundamental cocycle with coefficients in idèles, but the global
fundamental cocycle takes values in idèle classes. All products use the
multiplicative cocycle convention of `NormalizedTwoCocycle`.

Let $d:H\hookrightarrow G$ be an inclusion of finite groups. Take
representatives $r_i$ for the left cosets of $dH$ with $r_{dH}=1$. Write
$g r_i=r_{gi}d(k(g,i))$. Uniqueness gives
$k(gt,i)=k(g,ti)k(t,i)$ and $k(dh,dH)=h$.

Suppose $q:J\to C$ is a surjection of abelian $G$-groups, $y$ a
normalized two-cocycle on $G$ in $C$, and $z$ a two-cocycle on $H$ in
$J$. Suppose $qz$ differs from the restriction of $y$ by the coboundary
of a normalized cochain $b$. In `Representatives.adapt` we change $y$ by
the coboundary of
$$
 a(r_i d h)=(r_i\cdot b(h))\,y(r_i,d h).
$$
The result $Y$ represents the same cohomology class and satisfies
$Y(r_i,d h)=1$ and $Y(d k,d h)=qz(k,h)$. Applying its cocycle relation
twice gives
$$
 Y(g,r_i d h)=Y(g,r_i)\,(r_{gi}\cdot qz(k(g,i),h)).
$$
Consequently `lift` constructs a lift $B(g,r_i d h)$ with one arbitrary
factor above $Y(g,r_i)$, independent of $h$, and the explicit second
factor $r_{gi}\cdot z(k(g,i),h)$.

For an additive $G$-module with action $\rho$ and a bilinear evaluation
$e$ against $J$ with values in an abelian group, suppose
$\sum_h \rho(d h)x=0$. Summing by cosets also gives zero norm over $G$.
In the product $\prod_t e(\rho(gt)x,B(g,t))$ the arbitrary factors
cancel by the same norm condition on each coset. The result in
`eval_lift` is the product over $i$ of $T(r_{gi},k(g,i))$, where
$$
 T(a,k)=\prod_l e(\rho(a d(kl))x,a\cdot z(k,l)).
$$
The cocycle equation for $z$, cancellation of a constant by the norm
condition, and reindexing by left multiplication give
$T(a,kl)=T(a,k)T(a d k,l)$. Thus after pulling back along a homomorphism
$\pi:\Gamma\to G$ for which $e$ is equivariant, the product is an
actual one-cocycle on $\Gamma$ (`transfer_mul`).

A projection killing every translated factor kills the product. A
projection killing the factors translated by elements outside $dH$
retains exactly the original subgroup product on restriction to $H$.
These are `project_away` and `project_base`.
