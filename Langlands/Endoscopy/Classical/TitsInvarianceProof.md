# Why invariant sums lie in the split center

`Langlands.Endoscopy.ClassicalTits.invariance` proves
[`InvarianceStatement`](TitsInvariance.md). Let $L,M,N$ be standard Levi
data with relative maps $a$ from $L$ to $M$ and $b$ from $M$ to $N$.
Write $\gamma$ for the Galois generator of $L$. In the coordinates of
[TitsLevi](TitsLevi.md), the source split central lattice is

$$X=\{x\in\mathbb Z^n\mid \gamma x=x,\quad r\cdot x=0
      \text{ for all }r\in L.\mathrm{pos}\}.$$

A symmetry fixes $X$ pointwise, carries absolute coroots to absolute
coroots and permutes the returning set $R$ of positive coroots $u$ for
which $-au$ and $bau$ are positive. We exhibit enough symmetries to test
both conditions defining $X$.

## Fixed vectors of a reflection

For $r\ne 0$, the equation in `Reflects r s` is

$$(r\cdot r)(x-sx)=2(r\cdot x)r.$$

The left side vanishes exactly when $sx=x$, since $r\cdot r\ne 0$.
The right side vanishes exactly when $r\cdot x=0$, since $r$ is nonzero
and $\mathbb Z^n$ is torsion-free. Thus `Reflects.act_eq_self_iff` works
integrally, including when $r$ is twice a coordinate vector.

## The required symmetries

`Levi.Relative.galois_symmetry` uses the defining fixedness of $X$ under
$\gamma$. Standardness gives preservation of the positive system, and
additivity gives preservation of its negative. The relative maps intertwine
the three Galois actions, so these actions preserve the signs of $u,au,bau$
at their respective levels. The resulting equality $\gamma R=R$ is
`Levi.Relative.image_returning_galois`.

For $r\in L.\mathrm{pos}$, positivity excludes $-r$ from the positive
system, hence $r\ne 0$. In `Levi.Relative.reflection_symmetry`,
[`Coroot.reflection`](TitsCentralLatticeProof.md) gives a valid signed
permutation $s$ such that for each $x$ some integer $c$ satisfies

$$x-sx=cr,\qquad c(r\cdot r)=2(r\cdot x).$$

Multiplying the first equality by $r\cdot r$ proves the reflection equation.
The fixed-vector criterion now shows that $s$ fixes $X$ pointwise.
`Coroot.act_sign` gives preservation of absolute coroots up to sign on
positive inputs, and additivity handles negative inputs. The displacement
$cr$ also gives $sR=R$ by `Levi.Relative.image_returning_of_displacement`.
Indeed, the three positive representatives $u,-au,bau$ change by multiples
of the corresponding Levi coroots $r,ar,bar$. Their strictly positive
pairings with the respective levels are unchanged.

## The sum

Let $S$ be any finite set of lattice vectors invariant under every symmetry.
Reindexing by the injective action of each such permutation shows that it
fixes $D=\sum_{x\in S}x$ (`Coroot.fixed_sum`). Taking $\gamma$ gives
$\gamma D=D$. Taking the reflection for each $r\in L.\mathrm{pos}$ gives
$r\cdot D=0$ by the fixed-vector criterion. Hence $D\in X$. This argument
requires no membership of the elements of $S$ in $R$.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7, pp. 23–24, Lemma 1.7.1, and Appendix A.6, p. 153. The Borel-pair
condition in §1.7 motivates transport of the positive Levi systems. With
$a=w_1$ and $b=w_2$, the special case $S=R$ gives the split centrality
of the coroot sum $\lambda^\vee(w_2,w_1)$ on p. 153. The extension to
arbitrary invariant finite sets is a lattice deduction. It concerns the
connected source Levi before evaluation at $-1$ and uses no component
condition from `FullRelative`.
