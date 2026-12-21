# Arthur’s determinant and the index of fixed lifts

`arthurDeterminant` proves [`ArthurDeterminantStatement`](ArthurDeterminant.md)
for the matrix subgroup $\kappa_G$ of a [global realization](Global.md).
The key point is to count the fixed points of the quotient torus that have
fixed lifts. Write $X$ for the character lattice of the connected Galois-fixed
centre, $d=\theta-1$, and $S$ for the saturation of $dX$ in $X$. Put
\[
 K=\operatorname{Hom}(X,\mathbb C^\times)^\theta,\qquad
 B=\operatorname{Hom}(S,\mathbb C^\times)^{\theta|_S},\qquad
 r:K\longrightarrow B,\quad t\longmapsto t|_S.
\]
Then $B$ is the fixed group on the quotient torus, and $r(K)$ consists of
its points with fixed lifts. The result in these coordinates is
\[
 j=|\pi_0(\kappa_G)|\,[B:r(K)].
\]

## Identifying the kernel

The ambient character module is finitely generated, hence so are its
Galois coinvariants. Dividing the latter by torsion gives the finite free
$\mathbb Z$-module $X$ (`free_mod_torsion`). The theorem
[`fixedCoordinates`](FixedCoordinatesProof.md) supplies a topological
group isomorphism $e:\kappa_G\to K$. We retain its recovery identity,
so pulling $e(z)$ back along `splitMap` and applying inverse evaluation
recovers the original matrix $z$.

The hypothesis `GlobalData.semisimple` says that $d^2x=0$ implies $dx=0$.
By [`kappaFacts`](KappaProof.md), the component class of $t\in K$ maps
to $r(t)$ under an isomorphism $\pi_0(K)\simeq r(K)$. Thus $r(e(z))=1$
if and only if $e(z)$ has trivial class in $K/K^0$. Continuity of $e$ and
its inverse identifies this condition with $z\in\kappa_G^0$. This proves
`restriction_kernel` for the very same $e$ that recovers the matrix.

## Comparing orders and lifting characters

`comparison_of_coordinates` uses the equality of the component orders
and their positivity from `fixedCoordinates`. The group $B$ is finite
by `kappaFacts`, so the index is positive. The numerical part of that
theorem identifies $|\pi_0(K)|[B:r(K)]$ with the absolute determinant
of $d$ on $S_{\mathbb R}$. By the quotient comparison in
[`determinantFacts`](DeterminantProof.md), this is the absolute determinant
of $1-\theta$ on $X_{\mathbb R}/\ker d_{\mathbb R}$ and is the real image
of the positive rational $j$. Injectivity of $\mathbb Q\to\mathbb R$
gives the displayed formula over $\mathbb Q$. Cancelling the positive
component order makes $j=|\pi_0(\kappa_G)|$ equivalent to index one,
or equivalently to surjectivity of $r$.

The integral condition $\ker d+S=X$ gives surjectivity by `kappaFacts`.
For $\theta=1$ the kernel is all of $X$. For injective $d$, the image
$dX$ has full rank, so `Submodule.finiteQuotientOfFreeOfRankEq` gives a
finite quotient $X/dX$. Its positive order $n$ satisfies $nx\in dX$ for
every $x\in X$. Thus $S=X$ by saturation (`moving_eq_top_of_injective`).
In all three cases $r\circ e$ is the required surjection with kernel
$\kappa_G^0$, and the real determinant equals the component order.

Taking reciprocals in these cases gives the factor in Arthur,
*The Endoscopic Classification of Representations*, §3.2, printed p. 136,
(3.2.5) (`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
The index specifies exactly when the identification with all fixed
points of the quotient used on that page holds in the lattice model.
