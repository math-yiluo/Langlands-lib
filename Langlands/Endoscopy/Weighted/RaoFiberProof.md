# Centralizer fibers from face data independent of the representative

`Langlands.Endoscopy.Weighted.Unramified.raoFiber` proves
[`RaoFiberStatement`](RaoFiber.md) by applying `raoFiber_of_raoCover` to
[`raoCover`](RaoCoverProof.md). This supplies the finite cover of the moving
quotient described in [`RaoCoverStatement`](RaoCover.md). The statement page for
`RaoFiberStatement` gives the
conventions and the passages of Arthur, *The local behaviour of weighted
orbital integrals*, §6, (6.1)–(6.2), and of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, that it
formalizes. The proof obtains the separated height coefficients from
[`ChamberWeight.faceExpansion`](FaceExpansionProof.md), which proves
[`FaceExpansionStatement`](FaceExpansion.md). The reduction also uses
`parabolicIntegral` ([`ParabolicIntegralStatement`](ParabolicIntegral.md)),
`innerOrbit` ([`InnerOrbitStatement`](InnerOrbit.md)), `faceSections`
([`FaceSectionsStatement`](FaceDescent.md)) and `iwasawaFiber`
([`IwasawaFiberStatement`](IwasawaFiber.md)), and
`unipotentPoints_le_openKernel` from
`Langlands.BruhatTits.RationalPoints.DynamicSmoothAnnihilation`.

Write $P$ for the moving ambient orbit with character $\omega_P$ and
level $K=U.K$. The map $j:D(F)\to G(F)$ is `C.j`, identified with the
topological isomorphism onto $H$. Let $\iota:Y\to X$ be the closed
embedding of the centralizer twisted space and put $\omega=\omega_P\circ j$.

## One summand

`iwasawaPiece_of_raoCover` fixes a representative $g\in G(F)$, faces
$Q$ and $V\in\mathrm{faces}(R,a)$, a coefficient $f:E\to\mathbb C$,
coarse Iwasawa data $T$ at $Q$, parabolic measures $J$ on $D(F)$ with Levi
map $i:N\to D(F)$, and the data of `RaoFace`, except that the test of the
Levi orbit $W_0$ is now assumed to be the compact average
$J.\mathrm{compactConstant}\ \omega\ c\ \varphi$ of
$\varphi(y)=P.f(g^{-1}\iota(y)g)$ against
$c(k)=f(H^T_Q(j(k)g))$. It produces a moving orbit $W$ on the centralizer
with `IwasawaPiece` at $Q,V,f$ and the right measure of $J$.

* *Local constancy.* For each $x$ the coset $xK$ is a neighbourhood of
  $x$. Since $\omega_P$ is trivial on $K$, it is constant on $xK$, so
  $\omega_P$ is locally constant, and so is $\omega$ because $j$ is
  continuous. The right invariance `TwistedHeightData.height_right` makes
  the coarse height $H^T$ locally constant in the same way, so $c$ is
  continuous on the compact group of $J$.
* *The centralizer test.* Conjugation by $g$ is a homeomorphism of $X$
  with inverse conjugation by $g^{-1}$, continuous because $X$ is a
  topological twisted space. Composed with $\iota$ it is a closed
  embedding. The twisted unit test is the indicator of the compact open
  set $U.K\cdot U.\mathrm{origin}$, hence locally constant with compact
  support, and so is its pullback $\varphi$ along the closed embedding.
  This gives a Schwartz–Bruhat function on $Y$.
* *The Levi test and character.* The first clause of `parabolicIntegral`,
  applied to $J$, $\omega$, $c$ and $\varphi$, shows that the test of
  $W_0$ is locally constant with compact support. The character
  $\omega\circ i$ of $W_0$ is locally constant and unitary.
* *Triviality on the inner radical.* `RaoGeometry` identifies the
  radical of the further parabolic motion $U_1$ with the image of the
  unipotent points of a cocharacter under a closed embedding. The
  pullback of the character of $W_0$ along this embedding has open
  kernel, so `unipotentPoints_le_openKernel` shows that it is trivial on
  the unipotent points. Hence the radical of $U_1$ lies in the kernel of
  the character of $W_0$.
* *The cover.* Now `RaoCoverStatement` applies to $U_1$ and $W_0$ with
  the given components, density and agreement of the moving points. It
  gives the cover of $W_0$ restricted to $A_0$ for the orbit measure
  $\nu$, whose quotient measure is the left quotient measure of $J$.
* *Iwasawa factorization.* Every $x\in D(F)$ is a product $i(l)\,n\,k$
  with $l\in N$, $n$ in the radical of $J$ and $k$ in its compact group.
  Let $y=J.P.j(W_0.p(1))$ and let $V\subseteq D(F)$ be the set of $x$
  for which the right translate $y\cdot x$ lies in the image of the
  parabolic chart $(y',n)\mapsto y'\cdot n$ on $Y_0$ times the radical.
  The chart is a closed embedding, so $V$ is closed, and $S_0=VK_J$ is
  closed because $K_J$ is compact. Every product $i(l)nk$ lies in $S_0$,
  since $y\cdot i(l)n=(y_0\cdot l)\cdot n$ for $y_0=W_0.p(1)$ and the
  intertwining of the right actions by the chart. The Haar measure of
  $D(F)$ is the image of the product measure under
  $(l,n,k)\mapsto i(l)nk$ (`ParabolicMeasures.iwasawa`), and the preimage
  of the complement of $S_0$ is empty. So the open complement of $S_0$
  has Haar measure zero and is empty. Conversely, for $x=vk$ with
  $v\in V$, write $y\cdot v=y'\cdot n$, choose $l$ with $y'=y_0\cdot l$
  (the right action of $N$ on $Y_0$ is bijective at $y_0$), and conclude
  $v=i(l)n$ by injectivity of the right action of $D(F)$ at $y$.
* *The orbit.* The second clause of `innerOrbit`, applied to
  $W_0$ restricted to $A_0$, the cover, the factorization and the
  remaining face data, gives the moving orbit $W$ with `IwasawaPiece`.

## The expansion

`raoFiber_of_raoCover` proves the statement for a representative $g$.
The map $j$ is continuous, as the topological isomorphism onto $H$
followed by the inclusion of $H$. The second clause of
`faceExpansion` for $R',b$ gives coefficient functions $f_Q$
with `SeparateHeights`. The conclusion is that of `iwasawaFiber` for
these coefficients and the quotient measure $\sigma$. Its positivity
hypotheses are the given positive orthogonality of the negated twisted
and centralizer heights, at $j(x)g$, $j(x)$ and $x$. Its weight
hypothesis is the given one at the points $j(x)g$.

It remains to give, for each face $Q\in\mathrm{faces}(R',b)$ and each Levi
space in the support of $Q$ for the face sections, a moving orbit with
`IwasawaPiece` at the selected face $V$ and coefficient $f_Q$. The second
clause of `faceSections` shows that $V\in\mathrm{faces}(R,a)$. Unpack
`RaoFace` at $Q$ and $V$. Its quotient measure equality replaces $\sigma$
by the right quotient measure of $J$. Replace only the test of $W_0$ by
the compact average formed with $f_Q$ and keep all its other fields. The
hypotheses of `RaoFace` mention the test of $W_0$ nowhere, so they hold
for the modified orbit. Then `iwasawaPiece_of_raoCover` gives the summand.
