# Closed rational orbits of geometrically regular toral Lie vectors

The Levi integrals in Waldspurger, *À propos du lemme fondamental
pondéré tordu* (2009), §4.4, pp. 146–147, use the fact that the rational
adjoint orbit of a regular semisimple Lie algebra element is closed. The
neighbouring module `ToralOrbitClosed` states this in characteristic
zero, with a discriminant and torus-centralizer hypothesis. This module
states it over a nonarchimedean local field of either characteristic,
with a hypothesis that can be checked after any field extension.

## The predicate `IsRegularToral`

Let $G$ be an affine group scheme over a field $F$ and let
$x\in\mathfrak g(F)$ be a rational Lie vector (`RationalLie.Space G`).
`RationalLie.IsRegularToral G x` says the following. There are a field
extension $K/F$ (in the same universe as $F$), a split pinning $p$ of
the base change $G_K$ with maximal torus $T$, and a tangent vector
$\xi\in\operatorname{Lie}(T)(K)$ such that:

* every root $\alpha$ of $p$ has $d\alpha(\xi)\neq 0$. In Lean this is
  the dual-number part of `Lie.characterValue (p.rootDatum.root i) ξ`:
  the character $\alpha$ sends the dual-number point $1+\varepsilon\xi$
  to $1+\varepsilon\,d\alpha(\xi)$;
* some $g\in G(K)$ satisfies
  $\operatorname{Ad}(g)\,x_K = \xi$. Here $x_K$ is the image of $x$ in
  $\mathfrak g(K)$ (`GeometricLie.extend`), and $\xi$ is viewed in
  $\mathfrak g(K)$ through `Ngo.toralVector p` and the base-change
  identification `Lie.kernelBaseChangeLinearEquiv F K G K`.

When $K$ is a separable closure of $F$, this says that $x$ is
geometrically conjugate to a regular element of a split Cartan
subalgebra. Allowing every extension $K$ makes the predicate weaker and
the closedness statement stronger. Any rational vector that becomes
conjugate to such a toral vector after some extension satisfies the
predicate, for every rational form of $G$. For instance, the theorem
`LocalLieFamily.OrdinaryChart.ambient_conjugate` (module
`ChartDiscriminant`) concludes with exactly the conjugacy clause above
for the ambient points of an ordinary chart. Regular toral points of
tamely split Levi subgroups are covered in the same way.

## The statement

`RationalLie.RegularToralOrbitClosedStatement` concerns a nonarchimedean
local field $F$ of either characteristic and an affine group scheme $G$
over $F$ that is locally of finite type and connected reductive
(`IsConnectedReductive`, which includes smoothness). For every $x$ with
`IsRegularToral G x`, it says that the orbit
$\{\operatorname{Ad}(g)x \mid g\in G(F)\}$ (`MulAction.orbit
(rationalPoints G) x`) is closed in the module topology of
$\mathfrak g(F)$. It imposes no bound on the characteristic or the rank
and does not assume that the order of the Weyl group is invertible.
It also assumes nothing about closed orbits or compactness of
stabilizers.

The module topology is the local instance `actualDescentLieTop`.
Joint continuity of the adjoint action of $G(F)$, with the rational
point topology, on $\mathfrak g(F)$ is the theorem
`RationalLie.adjoint_continuous` in `ToralOrbitClosed`. It holds in
every characteristic.

This file states the theorem and does not prove it.

## A proof that works in every characteristic

The proof sketched here avoids generic smoothness of orbit maps, which
fails in positive characteristic. It uses three auxiliary statements,
each in its own module.

* `RationalLie.AdjointSliceStatement` (module
  `AdjointSliceNeighbourhood`): rational adjoint translates of a
  transversal linear slice through $y$ fill a neighbourhood of $y$.
* `RationalLie.RegularToralSemisimpleStatement` (module
  `RegularToralSemisimple`): $\operatorname{ad}x$ is killed by
  $X\cdot N(X)$ for some $N\in F[X]$ with $N(0)\neq 0$.
* `RationalLie.RegularToralCommutingFiniteStatement` (module
  `RegularToralCommuting`): only finitely many elements of the orbit
  $O$ of $x$ commute with $x$.

Let $y$ lie in the closure of $O$. Let
$V=\bigcup_k\ker(\operatorname{ad}y)^k$ be the Engel subalgebra of $y$.
Then $y\in V$, $[V,V]\subseteq V$, and $V+\operatorname{im}(\operatorname{ad}y)=\mathfrak g(F)$
by the Fitting decomposition of $\operatorname{ad}y$.

Every $s\in O$ also satisfies $\operatorname{ad}s\cdot N(\operatorname{ad}s)=0$.
For $s\in V$, write $\operatorname{ad}_V s$ for the restriction of
$\operatorname{ad}s$ to $V$. Since $\operatorname{ad}_V y$ is nilpotent,
$\det N(\operatorname{ad}_V y)=N(0)^{\dim V}\neq 0$. By continuity,
$N(\operatorname{ad}_V s)$ is invertible for all $s\in V$ in a
neighbourhood $M$ of $y$. Hence $\operatorname{ad}_V s=0$ for every
$s\in O\cap V\cap M$, and any two points of $O\cap V\cap M$ commute.

By the slice statement, $y$ lies in the closure of $O\cap V\cap M$.
Fix a point $s_0$ of this set. The whole set lies among the points of
$O$ that commute with $s_0$, and these are finite in number by the
finiteness statement applied to the conjugate $s_0$ of $x$. The module
topology is Hausdorff, so $y$ belongs to this finite subset of $O$.
