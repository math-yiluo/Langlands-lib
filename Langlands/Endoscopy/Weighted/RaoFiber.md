# Centralizer fibers from face data independent of the representative

`RaoFiberStatement` is a sufficient criterion for the fiber expansion in
[`MovingOrbit.Outer`](OuterFiber.md). Its origin is the separation of
heights in Arthur, *The local behaviour of weighted orbital integrals*,
§6, (6.1)–(6.2), pp. 250–252, applied to the modified weights in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. This module states the criterion. It does
not construct the face data in a particular group.

## The expansion

Work over a nonarchimedean local field of characteristic zero. Let $P$
be a moving orbit for the subgroup $Z$ of $G(F)$ on a topological twisted
space $X$, with the twisted unit test and unitary character trivial on its
compact level. Take centralizer height data $C$ for the ambient and
centralizer root sets $R',R$ and Levi spaces $b\le a$ in the same Euclidean
space. Require the negatives of both height systems to be positive
orthogonal. Identify $C.j$ with a topological isomorphism $j$ from $D(F)$
to a subgroup of $G(F)$. Give a closed embedding $\iota$ of the
centralizer twisted space $Y$ into $X$ intertwining conjugation by $j$.
Use a subgroup $A$ of the centralizer Levi image and a measure $\sigma$
on $A\backslash D(F)$.

Assume the shifts avoiding $S$ are dense in the parameter torus.
All eventual conditions refer to approach to one through these shifts.
Choose [face sections](FaceDescent.md) and finite lists of roots
$\beta_i\in R'$ and $\alpha_i\in R$ such that
$\alpha_i|_b=c_i\beta_i|_b$ with $c_i\ge 0$. Given real parameters
$t_i(h)$, require that eventually, wherever the translated test is
nonzero, $P.v$ equals the twisted weight formed with the ambient heights
modified by $\beta_i,c_it_i(h)$. Require `RaoFace` below for each face
$Q$ of the ambient arrangement and each Levi space in its descent
support, with $V$ the corresponding selected centralizer face.

Then for each $g\in G(F)$ there exists a finite complex linear
combination $u$ of [parabolic terms](OuterFiber.md) for $A,\sigma$ and
the scalar $P.\delta$, such that eventually

$$
  (P.\mathrm{integrand}\ h)(Z\,j(q.\mathrm{out})g)=u(h)(q)
  \quad\text{for every }q\in A\backslash D(F).
$$

Here `out` is the chosen quotient representative. The linear combination
and the neighborhood may depend on $g$. Its coefficients are independent
of $h$, and the equality holds as an equality of functions.

## The face data

`RaoFace` uses coarse twisted Iwasawa data $T$ at $Q$ and parabolic
measures $J$ on $D(F)$ with Levi map $i:N\to D(F)$, twisted embedding
$j_0:Y_0\to Y$, radical $U_J$ and compact group $K_J$. Its right quotient
measure is $\sigma$. Require $U_J$ to lie in the kernel of
$\omega=P.\omega\circ C.j$ and $K_J$ in the centralizer compact level.
For $m=i(l)$ and $n\in U_J$, require $C.j(mn)$ to factor as a
$Q$-radical element times a coarse Levi element, and $mnm^{-1}$ to lie
in the chamber radicals above $V$.

* Give a moving orbit $W_0$ on $Y_0$ for a subgroup $H_0$ of $N$
  containing the subgroup $A_0$ of the left quotient of $J$. Its
  character is $\omega\circ i$. Its test can be replaced freely.
* Give a further parabolic motion with ambient subgroup $H_0$, right
  invariant Levi Haar measure, and [`RaoGeometry`](RaoCover.md) for
  $W_0$. Its moving point maps eventually to $W_0.p$. Use the ambient
  Haar measure of this motion for an orbit measure at $A_0$ whose
  quotient measure equals the left one of $J$. Require
  [`Components`](DensityComponents.md) for this measure and the motion's
  right orbit measure.
* Eventually $P.p=\iota(j_0(W_0.p))$, and
  [`LeviControl`](LeviControl.md) holds for $j_0(W_0.p)$ with respect
  to the centralizer Levi image, $A,\sigma,\omega$. Require a Jacobian
  $u$ for $J$ there with $P.\delta=W_0.\delta\,u$. At every $l$ the
  weight of $W_0$ is the retained weight at $V$ of the centralizer
  heights at $i(l)$ with parameters $\alpha_i,t_i(h)$.

The order of these choices matters. The data precede the choice of $g$
and of a separating coefficient $f_Q$. Only the test of $W_0$ changes
when forming the compact constant term from
$y\mapsto P.f(B.\mathrm{conj}\ g\ (\iota y))$ and
$k\mapsto f_Q(H^T_Q(C.j(k)g))$. The intended reduction uses
[`RaoCoverStatement`](RaoCover.md) for this test,
[`InnerOrbitStatement`](InnerOrbit.md) for the resulting orbit, and
[`IwasawaFiberStatement`](IwasawaFiber.md) to sum over the faces.
