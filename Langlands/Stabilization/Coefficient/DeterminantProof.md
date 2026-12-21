# The determinant on the fixed-space quotient and the exchange of two factors

`determinantFacts` proves [DeterminantStatement](Determinant.md) by combining
`quotientDeterminant` and `exchange`. The first theorem compares the two
absolute determinants in the [character coordinates](Global.md) of the
central torus. The second gives an example where a fixed point of the
quotient torus has no fixed lift.

## Comparing the determinants

Let $X$ be a finite free integral lattice, let $\theta$ be an automorphism
and put $d=\theta-1$. Assume $d^2x=0\Rightarrow dx=0$. By
[`mem_movingLattice_iff`](KappaProof.md), the moving lattice $S$ is the
saturation of $dX$. In particular $dX\subseteq S$. If $x\in S\cap\ker d$,
write $nx=dy$ for some nonzero integer $n$. Then $d^2y=0$, so $nx=dy=0$
and hence $x=0$. The proof uses `movingLattice_disjoint_ker` for this step.
It follows that $m=d|_S$ has nonzero integral determinant.

Write $i$ for the inclusion of $S$ and $p$ for $-d$ with codomain restricted
to $S$. Thus $ip=1-\theta$ and $pi=-m$. Extend scalars to an ordered field
$K$, writing $V_K=K\otimes_{\mathbb Z}X$ and $S_K=K\otimes_{\mathbb Z}S$.
By `LinearMap.det_baseChange` and the determinant formula for a scalar
multiple, the absolute determinant of $p_Ki_K$ is the image in $K$ of
$|\det_{\mathbb Z}m|$. In particular $p_Ki_K$ is invertible.

The lemma `quotient_factorization` now gives an isomorphism
\[
 S_K\longrightarrow V_K/\ker d_K,\qquad s\longmapsto [i_Ks].
\]
Indeed $i_K$ is injective since $p_Ki_K$ is. If $i_Ks$ maps to zero in the
quotient, then $i_Kp_Ki_Ks=0$, giving $p_Ki_Ks=0$ and $s=0$. To represent
$[v]$, solve $p_Ki_Ks=p_Kv$. Then $i_Ks-v\in\ker(i_Kp_K)=\ker d_K$.
The isomorphism intertwines $p_Ki_K$ with the map induced by $1-\theta$,
so their determinants agree by `LinearMap.det_conj`.

Applying this argument over $\mathbb Q$ and $\mathbb R$ proves that both
absolute quotient determinants come from the same positive integer.
The real value also equals `movingDet`, since the sign change on $S$ has
absolute determinant one. This compares the quotient convention of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.2, p. 706 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`),
with the moving-space convention in Arthur, *The Endoscopic Classification
of Representations*, §3.2, p. 136, (3.2.5)
(`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).

## A fixed point with no fixed lift

Take $X=\mathbb Z^2$ with $\theta(a,b)=(b,a)$. The first coordinate of
$d^2(a,b)$ is $2(a-b)$, which gives the required kernel condition.
Every element of $dX$ lies on the antidiagonal, as does every element
with a nonzero multiple in $dX$. Conversely $(a,-a)=d(0,a)$, so this
antidiagonal is exactly $S$. First projection identifies $S$ with
$\mathbb Z$ and conjugates $m$ to multiplication by $-2$. Consequently
`movingDet` and both absolute quotient determinants are $2$.

Every fixed character of $X$ takes the same value on $\theta(0,a)$ and
$(0,a)$, so it is trivial on $S$. Thus `exchange_range` gives the trivial
image for restriction $r$. By [`kappaFacts`](KappaProof.md), the component
group is isomorphic to that image and its order times the index of the
image equals `movingDet`. The component group therefore has order $1$,
and the index is $2$. As the subgroup is trivial, this index is also the
order of the fixed group on the quotient torus.

In coordinates, the ratio of the two torus coordinates is inverted under
exchange. Its fixed values are $1$ and $-1$, and a fixed pair has ratio
$1$. This exhibits the lifting obstruction in the identification preceding
Arthur's (3.2.5) when applied to arbitrary central tori with an automorphism.
