# The inner orbital integrals in centralizer descent: proof

`Langlands.Endoscopy.Weighted.Unramified.iwasawaFiber` proves
[`IwasawaFiberStatement`](IwasawaFiber.md). The statement page gives the
conventions and the passages of Arthur, *The local behaviour of weighted
orbital integrals*, §6, (6.1)–(6.2), and of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, that it
formalizes. The module proves the reduction
`iwasawaFiber_of_iwasawaChange : IwasawaChangeStatement → IwasawaFiberStatement`
and applies it to `iwasawaChange`, the proof of
[`IwasawaChangeStatement`](IwasawaChange.md) in `IwasawaChangeProof`.
Nothing is integrated: the argument is a pointwise identity between
integrands on the inner quotient $A\backslash D(F)$, together with the check
that each summand is a member of `parabolicTerms`.

Notation: $j:D(F)\to G(F)$ is the homomorphism `C.j`, identified with the
topological isomorphism onto $H$; $P$ is the moving ambient orbit with
character $\omega_P$; $H'$ and $H_D$ are the twisted and centralizer
heights `C.twisted.height` and `C.centralizer.height`; $w_V$ is
`retainedWeight R a · α (t h) V`; and for a face $Q$ and a Levi space $J$
in `D₀.support Q`, $d_{Q,J}$ is
`dDescent b (centralSpace (leviRoots R' Q)) a J`.

## Local constancy of Iwasawa heights

`TwistedHeightData.isLocallyConstant_height`: for twisted height data $T$
with level $K=U.K$, the map $x\mapsto T.\mathrm{height}(x)$ is locally
constant on the topological group $G(F)$. The coset $xK$ is an open
neighbourhood of $x$, as the preimage of the open subgroup $K$ under the
homeomorphism $y\mapsto x^{-1}y$, and for $y=x(x^{-1}y)$ with $x^{-1}y\in K$
the right invariance `TwistedHeightData.height_right` gives
$T.\mathrm{height}(y)=T.\mathrm{height}(x)$.

## Each chart gives a summand

Choose, for each face $Q$ of `faces R' b` and each $J$ in `D₀.support Q`,
an inner orbit $W_{Q,J}$ satisfying `IwasawaPiece` with $V$ the selected
face `D₀.selected Q J` and coefficient function $f_Q$. Unpacking
`IwasawaPiece` gives the coarse data $T$, the parabolic measures, the Levi
orbit $W_0$, the test $\varphi$ and the compact coefficient
$c(k)=f_Q(H^T_Q(j(k)g))$.

* The map $j$ is continuous, since it is the topological isomorphism onto
  $H$ followed by the inclusion of $H$. Hence $k\mapsto j(k)g$ is
  continuous on the compact subgroup of the chart, and $c$ is the
  composite of this map with the locally constant height of $T$ and then
  with $f_Q$ applied at the face $Q$. A locally constant function is
  continuous, so $c$ is continuous; no continuity of $f_Q$ is used.
* With this $c$ the remaining fields of `MovingOrbit.Parabolic` for
  $W_{Q,J}$ are fields of `IwasawaPiece`: the quotient measure, the
  Schwartz–Bruhat test, continuity of the character and triviality on the
  radical, the compact constant term, the Levi character, the radical
  cover, and, eventually in $h$, the moving points, the Jacobian and the
  separation $v_{W,h}(mnk)=v_{W_0,h}(l)\,c(k)$ on the nonzero locus of the
  test.
* `IwasawaPiece` also gives, eventually, $\delta_W(h)=\delta_P(h)$ and the
  integrability of the integrand of $W_{Q,J}$. So the integrand of
  $W_{Q,J}$ lies in `parabolicTerms S A ν P.δ`.

## The weight of a summand

Fix $Q,J$ and $h$ in the eventual set of `IwasawaPiece`, and let $x\in
D(F)$ with $P.f(j(x)g\cdot P.p(h))\neq0$, where the dot denotes twisted
conjugation. By `IwasawaPiece` the test of $W_{Q,J}$ at $x$ equals this
ambient value. Let $p$ be face projections of $H'(j(x)g)-H'(j(x))$ in the
sense of `ProjectsOnFaces`. Write $x=mnk$ with $m$ the image of a Levi
point $l$, $n$ in the radical and $k$ in the compact subgroup of the chart,
which lies in $U_D.K$. The separation clause of `IwasawaPiece` gives

$$
v_{W,h}(x)=v_{W_0,h}(l)\,c(k),\qquad v_{W_0,h}(l)=w_V(H_D(m)).
$$

The factorization conditions of `IwasawaPiece` are the hypotheses of the
second part of `IwasawaChangeStatement` for $m,n,k$ and the coarse data
$T$, with the positivity of the three negatives supplied by the hypothesis
of `IwasawaFiberStatement`. It gives $p_Q=H^T_Q(j(k)g)$ and
$w_V(H_D(x))=w_V(H_D(m))$. Therefore

$$
v_{W_{Q,J},h}(x)=f_Q(p_Q)\,w_V(H_D(x)).
$$

The character of $W_{Q,J}$ is $\omega_P\circ j$.

## The expansion

Set

$$
u=\sum_{Q}\sum_{J}\omega_P(g)\,d_{Q,J}\cdot(\text{integrand of }W_{Q,J}),
$$

a finite complex linear combination of members of `parabolicTerms`, with
coefficients independent of $h$. The eventual sets of `IwasawaPiece` for
the finitely many pairs $(Q,J)$ and the eventual weight hypothesis on $P$
intersect in an eventual set (`Filter.eventually_all` over the finite
types of faces and Levi spaces). Fix $h$ there and a coset $q$, and let
$x$ be its chosen representative `q.out`, which `outerFiber` also uses.
Then the fiber at $q$ is

$$
P.f(j(x)g\cdot P.p(h))\,\omega_P(j(x))\,\omega_P(g)\,v_{P,h}(j(x)g),
$$

and the integrand of $W_{Q,J}$ at $q$ is
$P.f(j(x)g\cdot P.p(h))\,\omega_P(j(x))\,v_{W_{Q,J},h}(x)$.

* If the ambient test vanishes at $j(x)g\cdot P.p(h)$, both sides are zero.
* Otherwise the weight hypothesis of `IwasawaFiberStatement` makes
  $v_{P,h}(j(x)g)$ the modified twisted weight with parameters $c\,t(h)$.
  The first part of `IwasawaChangeStatement` gives face projections $p$ and

  $$
  v_{P,h}(j(x)g)=\sum_{Q}f_Q(p_Q)\sum_{J}d_{Q,J}\,w_{V_{Q,J}}(H_D(x)).
  $$

  By the previous section each term $f_Q(p_Q)\,w_V(H_D(x))$ is
  $v_{W_{Q,J},h}(x)$. Re-indexing the sums over the attached finite sets
  (`Finset.sum_attach`) and distributing the common factor gives
  $\mathrm{outerFiber}(q)=u(h)(q)$.
