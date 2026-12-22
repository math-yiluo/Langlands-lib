# The filtration for the orbit polynomial

`RaoGradingStatement` concerns the Lie algebra of a smooth affine group
scheme $G$ over a characteristic-zero field $F$. It supplies the
filtration hypotheses for [the construction of the orbit polynomial](RaoForms.md)
and rational points in the orbit used by that construction. This is a
derived algebraic criterion for the Lie algebra density in Arthur,
*The local behaviour of weighted orbital integrals*, §5, p. 246, in the
shift argument of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. The file states the criterion
without a proof.

## Filtration and raising

Assume a symmetric nondegenerate invariant bilinear form $\beta$ on
$\mathfrak g=\operatorname{Lie}(G)(F)$. Let $\chi$ be a cocharacter
defined over $F$. Write $H=d\chi(1)$ and suppose $(H,X,Y)$ is an
$\mathfrak{sl}_2$-triple for some $Y$, or $H=X=0$. For the adjoint
weight spaces $E_i$ of $\chi$ write $W_n=\sum_{i\ge n}E_i$ as in
[TriangularOrbit](TriangularOrbit.md). The conclusions are $X\in E_2$,
$$
 W_n^\perp=W_{1-n},\qquad [W_n,W_m]\subseteq W_{n+m},\qquad
 [X,W_n]=W_{n+2}\quad(n\ge-1),
$$
where only the last assertion requires $n\ge-1$. In particular, the
map on $W_{-1}$ has image $W_1=W_0^\perp$ and the map on $W_0$ has
image $W_2=W_{-1}^\perp$. The first is the bracket image for the
polynomial and the second is the infinitesimal orbit condition.

By [CocharacterGrading](../../GroupScheme/Lie/CocharacterGrading.md)
the $E_i$ span and are the eigenspaces for $\operatorname{ad} H$ at the
indicated integers. Invariance pairs opposite weights perfectly.
For $d>0$ the map $[X,-]:E_{-d}\to E_{2-d}$ is injective since a
nonzero vector in its kernel would be a primitive vector of negative
weight in a finite-dimensional module. Taking the adjoint gives
surjectivity $E_{d-2}\to E_d$. The zero case has only weight zero.

## Rational orbits

Every $X+y$ with $y\in W_3$ lies in the orbit of $X$ under the rational
points of the dynamic unipotent subgroup of $\chi$. More generally
$c^2 X+y$ belongs to the orbit under the rational parabolic of $\chi$
for all $c\in F^\times$. The first assertion uses the positive-weight
lifts above in the triangular orbit theorem with the whole Lie algebra
and the identity group map. For the second one applies the cocharacter
at $c$ first, then the unipotent element for $c^{-2}y$. These conclusions
concern actual points and make no topological assumption on $F$.
