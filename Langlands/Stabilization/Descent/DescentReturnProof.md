# Simple orbits and root pairings under the first return

`Langlands.Stabilization.Descent.descentReturn` proves
[`DescentReturnStatement`](DescentReturn.md). It derives the rank and
pairing restrictions used in the diagram cases of MW III.6.1 from a
[realized row](DescentGeometry.md) and a [valid cycle](DescentCycles.md).
The argument works before imposing any saturation condition.

Write $S$ for the chosen absolute factor, $\theta$ for the twist, $p$ for
its period on $S$ and $\delta=\theta^p$ for the first return. Write
$C(x,y)$ for the pairing of the root of $x$ with the coroot of $y$.

## Bounding the number of translated vertices

Let $d$ be the number of copies and $n$ the number of vertices of the
chosen component. The component itself lies in its orbit under the cycle
stabilizer, so `Copies.equiv` supplies an element of `Fin d`. This proves
$d>0$. The rank hypothesis gives

$$
  dn \le \operatorname{rank}_{\mathbb Z} W.\mathrm{lattice}(S).
$$

`rankFromBase` bounds the right side by the number of distinct restricted
simple roots. In fact `span_int_root_support` places every absolute root of
$S$ in the integral span of the simple roots of `D.basis`. Applying the
linear map `resCh` places its restriction in the span of the restrictions
of `D.base`, by `Cycle.Valid.root` and `Cycle.Valid.basis`. A finite
spanning set bounds the rank by its cardinality.

`restrictTwist` proves invariance of restriction under all nonnegative
powers of $\theta$. The geometric root datum identifies the Cartan
integers with pairings preserved by the same powers. Thus the permutation
`D.simple` preserves the simple Cartan matrix and leaves the restriction
map constant on its orbits. `numberDiagram` conjugates that permutation
by a numbering from [`HasShape`](DescentShape.md). `diagramBounds`
uses the following cases.

* For $A_{2m}$ and $A_{2m-1}$, consecutive vertices must still be
  consecutive. `RootDatumPathWeights.walk_eq_id_or_rev` and nonidentity
  force reversal. The first $m$ vertices meet all orbits. There is no
  fixed vertex in the even case. In the odd case there is at most one
  fixed vertex and the distinct members of each pair are nonadjacent.
* For an involution on $D_m$, $m\ge4$, a moved vertex and its image
  have the same restriction. Noninjectivity gives the strict bound
  $dn<m$. When $m\ge5$, `CartanDNumbering.eq_id_or_forkSwap_of_preserves`
  identifies the symmetry with exchange of the fork tips. In rank four,
  `fixes_center` leaves three leaves. `forkMates` checks that an
  involution on them moves at most one pair. In both cases distinct
  mates have pairing zero.
* For $E_6$, `CartanE6Root.eq_id_or_symmetry_of_preserves` gives the
  exchange of the equal arms. In the zero-based numbering the first four
  vertices meet every orbit, and distinct mates are orthogonal.
* For triality on $D_4$, the center is fixed. A moved vertex and its
  first two images are distinct and exhaust the leaves. This gives the
  bound $dn\le2$.

## A double restriction forces a nonorthogonal mate

Suppose the restriction of $x\in S$ has a double among the ambient
restricted roots. By `Geom.short_iff` and `RootOrbit.Twist.S_one_structure`,
the absolute period of $x$ is $2t$ with $t>0$, and
$C(x,\theta^t x)=-1$.

`returnOfPairing` shows that $p$ divides $t$. Membership in the reduced
system depends only on restriction, so $\theta^t$ preserves it and takes
paths of nonzero pairings to such paths. Vanishing of a pairing is
symmetric. Hence every root of $S$ can be reached from $x$. The edge from
$x$ to $\theta^t x$ followed by the translate of such a path shows that
$\theta^t S\subseteq S$. Finiteness and injectivity give equality, and
`Cycle.Valid.period` gives the divisibility.

Writing $t=pk$, `shortMate` cancels $p>0$ in
$p\ell(x)=2pk$, where $\ell(x)$ is the period under $\delta$. This
positive even length divides the order of $\delta$, which is two or
three. Thus the order and length are both two and $k=1$. In particular
triality is impossible, and in the involution case $x$ is moved with
$C(x,\delta x)=-1$.

## Passing from simple roots to all roots

For order two, `Cycle.Valid.based` and `Cycle.Valid.turn` identify the
simple action on the support of `D.basis` with `D.simple`. The involution
preserves that support in both directions. The simple matrix is symmetric,
and `Cycle.Valid.cartan` transports preservation of pairings to `D.datum`.
These are the inputs to [`descentInvolution`](DescentInvolutionProof.md).

On the even path every fixed root is a sum of two exchanged roots.
Restricting the sum gives twice the restriction of either summand, which
proves `Long`. In the other involution cases the orthogonality of distinct
simple mates extends to all moved roots. This contradicts the pairing
$-1$ above and excludes `Short`.

On the odd path the bound of one fixed simple gives even $C(x,y)$
whenever both roots are fixed. For the fork the single moved pair and
orthogonality give even $C(x,y)+C(x,\delta y)$ for all roots, in particular
when $\ell(y)=2$. The fixed-root tests use the equivalence between minimal
period one and being fixed.
