# The change from fixed parameters to conjugacy classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3 (2), p. 61, identify the two parameter groups, after
passage to the relative torus, with the fixed points of a twist and the
quotient by the image of $1-\widehat\theta$. In vol. 2, VI.6.2, p. 706,
and VI.6.5, p. 709, the degree of this change of parameters accounts for
the change from $i$ to $i'$ in sums (3) and (2).

`TorusParameterStatement` is the torus calculation in these coordinates.
Take a finite free integral character lattice $X$, an automorphism
$\theta$ and $T=\operatorname{Hom}(X,\mathbb C^\times)$. The action on
points is by precomposition. Write $d=1-\theta$ on $X$ and suppose
$\ker d^2=\ker d$, the semisimplicity condition at eigenvalue one.
This allows general twists satisfying this condition, including the
permutation actions used on the relative torus in I.3.3.

`torusDifference` sends $t$ to $t\circ d$. The inclusion of
`Coefficient.torusFixed` into $T$ followed by projection is

$$p=\texttt{torusParameter}\colon T^\theta\longrightarrow
T/\operatorname{im}(1-\theta).$$

It is surjective, with finite kernel of order

$$J=\left|\det\left(d_{\mathbb Q}\mid
(X\otimes\mathbb Q)/\ker d_{\mathbb Q}\right)\right|,$$

using `Coefficient.quotientDet`. For every finite subset $S$ of the
quotient the preimage is finite, and every complex-valued function on
$S$ satisfies

$$\sum_{x\in p^{-1}S} f(p(x)) = J \sum_{y\in S} f(y).$$

The finiteness assumption concerns the selected classes, for instance
the elliptic part of the parameter set. No finiteness of the full torus
is required. The statement concerns the relative torus itself. The
identifications with fixed centres of dual groups and the expression of
$J$ as a ratio of ambient and Levi determinants are separate comparisons.
