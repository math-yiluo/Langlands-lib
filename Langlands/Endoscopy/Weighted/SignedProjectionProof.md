# Polynomial continuation of the centralizer weight identity: proof

`Langlands.Endoscopy.Weighted.ChamberWeight.signedProjection` proves
[`SignedProjectionStatement`](SignedProjection.md), the extension to differences of
chamber heights used with the product of root and height families in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The two parts are `weightLine` and `signedDescent`. The proof
combines three results of the Library: the regular line formula `rayFormula` of
[the chamber weight proof](ChamberWeightProof.md), the Euclidean descent identity
`twistedWeight_eq_sum_descent` of [`CentralizerDescent`](CentralizerDescent.md)
with its two inputs `weightHull` and `WeightProjection.weightProjection`, and the
restriction of positive orthogonal sets to faces, `isPositiveOrthogonalSet_face`.

## Orthogonal sets

The proof works with `IsOrthogonalHeights` from
[the splitting formula](HeightSplitting.md): across chambers adjacent along $v$
the difference $H_P-H_{P'}$ is a real multiple of $v$, with no sign condition.
This condition is linear in the heights.

* `orthogonal_of_neg_pos`: if $-Y$ is a positive orthogonal set, $Y$ is orthogonal.
* `orthogonal_of_signed`: a signed height $U-V$ is orthogonal, with multiplier
  $s-r$ when $-U$ and $-V$ have multipliers $r,s\ge0$.
* `orthogonal_line`: if $H$ and $K$ are orthogonal, so is $H+tK$ for every real $t$.
* `pos_line`: if $-U$ and $-V$ are positive orthogonal sets and $t\ge0$, then
  $-(U+tV)$ is a positive orthogonal set, with multiplier $r+ts\ge0$.

By `isFamily_heightFamily_of_orthogonalHeights` the exponentials of orthogonal
heights form a $(G,M)$-family. This is the family part of `WeightLineStatement`.

## The weight on a line

`weightLine_of_orthogonal` treats orthogonal $H,K$ for a root set $R$ and a Levi
space $a$. Put $n=\dim(a\cap\operatorname{centralSpace}(R)^\perp)$. By `rayFormula`
there is a regular direction $\Lambda$, fixed before $t$ is chosen. For every
real $t$ the heights $H+tK$ give a family, so `rayFormula` with shift $z=0$
evaluates their weight as

$$
  \frac{1}{n!}\sum_P \bigl(-i\Lambda(H_P)-i\Lambda(K_P)\,t\bigr)^n\,
    \theta_P(i\Lambda)^{-1}.
$$

This is the value at $t$ of the complex polynomial

$$
  p(X)=\frac{1}{n!}\sum_P \bigl(c_P X+d_P\bigr)^n\,\theta_P(i\Lambda)^{-1},
  \qquad c_P=-i\Lambda(K_P),\quad d_P=-i\Lambda(H_P),
$$

whose coefficients do not depend on $t$. `natDegree_line` bounds its degree by $n$:
each linear factor has degree at most one, and multiplication by constants and
finite sums do not raise the degree. `weightLine` applies this to signed heights
through `orthogonal_of_signed`.

## Descent along a half line

Let $H'=U'-V'$ and $H=U-V$ be matched as in `SignedUnder`, and let $\xi$ be a
transverse offset. Write $z$ for $\operatorname{centralSpace}(R')$, which lies in
$b$ by `centralSpace_le_of_isLeviSpace`.

The left side. Since $U'$ and $V'$ are orthogonal, `weightLine_of_orthogonal`
gives a polynomial $p$ with $p(t)$ equal to the weight of $U'+tV'$ for $R'$ and $b$
for every real $t$.

The right side. `descentWeight_line` shows that $t\mapsto$
`descentWeight R b z a ξ (U + t • V)` is a polynomial $q$. The descent weight is
the sum over the Levi spaces $L$ of $a$ of `dDescent b z a L` times the weight of
the heights restricted to the descent section $Q_L$. A term with vanishing
coefficient is the zero polynomial. Otherwise `faceSpace_descentSection` shows that
$Q_L$ is a face of $a$. Then `isRootSet_leviRoots` and
`isLeviSpace_leviRoots_of_mem_faces` make the Levi roots of $Q_L$ a root set with
Levi space $a$. By `isPositiveOrthogonalSet_face` the restricted negative heights
$S\mapsto -U(Q_L\cup S)$ and $S\mapsto -V(Q_L\cup S)$ are positive orthogonal sets
for these roots, so `weightLine_of_orthogonal` applies to the restricted heights.
`poly_sum` adds the polynomials of the terms.

Agreement for $t\ge0$. By `pos_line` the negatives of $U'+tV'$ and $U+tV$ are
positive orthogonal sets. `heightsUnder_line` shows that the pair satisfies
`HeightsUnder`, since the orthogonal projection onto $b$ is linear. Then
`twistedWeight_eq_sum_descent`, applied with `weightHull` and
`WeightProjection.weightProjection`, gives $p(t)=q(t)$.

Continuation. The polynomials $p$ and $q$ agree at the natural numbers, an
infinite set, so `Polynomial.eq_of_infinite_eval_eq` gives $p=q$. At $t=-1$ the
heights are $U'+(-1)V'=H'$ and $U+(-1)V=H$, so the weight of $H'$ equals the
descent weight of $H$. The values at $t=-1$ are spectral weights defined by the
regular limit; the convex hull description of `weightHull` is used only for
$t\ge0$.
