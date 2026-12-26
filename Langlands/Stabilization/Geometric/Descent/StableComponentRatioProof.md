# Rational components as central translations: the proof

`Langlands.Stabilization.Geometric.Descent.stableComponentRatio` proves
[`StableComponentRatioStatement`](StableComponentRatio.md), the identification in James Arthur, *A stable trace formula II. Global descent
formulas*, §2, p. 27 after (2.11), of the rational points of a component group
with the central translations preserving a geometric conjugacy class.

Notation is as in the statement: $F$ has characteristic zero, $L=\bar F$,
$q:G\to Q$ is a central quotient by the induced torus $i:Z\hookrightarrow G$,
$x\in G(F)$ has connected full centralizer $C$, $y=q(x)$, $D$ is the full
centralizer of $y$ in $Q$ and $P=D/D^\circ$ is the component model
`Components.model D.group`, with projection $\pi:D\to P$.

`stableComponentRatio_main` proves the conclusion of the statement for one
central quotient and one section, assuming in addition

$$
 C^\circ = q^{-1}(D^\circ)\quad\text{as subgroup functors of } G
$$

(the hypothesis written `HN` in the file). This equality is the first
assertion of [`RationalComponentRatioStatement`](RationalComponentRatio.md),
and `stableComponentRatio_of_rational` derives `StableComponentRatioStatement`
from `RationalComponentRatioStatement` by supplying it. Finally
`stableComponentRatio` applies this to `rationalComponentRatio`, the proof of
`RationalComponentRatioStatement` in the module
[`Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof`](RationalComponentRatioProof.md).
Nothing else from that proof is used.

## Geometric points as test points over $F$

All geometric arguments take place with $L$-points regarded as points with
values in the test object `Ω F` $=\operatorname{Spec} L$ over $\operatorname{Spec} F$,
so that facts about subgroup functors over $F$ apply to them directly.

* `Geo H` is $H(L)$ in the coefficient convention, `gmap f` the induced
  homomorphism, and `bar` the extension $H(F)\to H(L)$ (`toUnit_comp`
  identifies it with composition with $\operatorname{Spec}L\to\operatorname{Spec}F$).
  It is multiplicative and natural (`bar_map`), and injective when $H$ is
  affine (`bar_injective`).
* `conj σ` is the action of $\sigma\in\operatorname{Gal}(L/F)$; it fixes
  extended points (`conj_bar`) and commutes with homomorphisms (`conj_map`).
  `descend` is Galois descent: for affine $H$, a Galois-fixed point of $H(L)$
  is the extension of a point of $H(F)$. It uses
  `GaloisPoint.mem_range_extend_iff_algebraic` from
  `Langlands.GroupScheme.AlgebraicGaloisPointDescent`, where characteristic
  zero enters.
* `eps H` is `baseChangeCoeffEquiv`, the isomorphism from the rational points
  of the base change $H_L$ to $H(L)$. It is natural (`eps_map`) and carries the
  extension of a rational point to `bar` of it (`eps_extend`). It translates
  the statement, which is phrased with points of base changes, into $L$-points.

## The geometric inputs

* `kernel_geo`: the kernel of $q$ on $L$-points is $i(Z(L))$, from the fppf
  quotient property of $q$; `central_geo`: $i(Z(L))$ is central.
* `surjective_geo`: $q:G(L)\to Q(L)$ is onto, by
  `inducedTorusQuotientPointSurjectivity` applied over $L$.
* `mem_full_geo`, `mem_full_rat`: the points of $D$ are the points of $Q$
  commuting with $y$, over $L$ and over $F$, by representability of the point
  centralizer.
* `proj_ker_geo`, `proj_surjective_geo`: the kernel of $\pi$ on $L$-points is
  $D^\circ(L)$, and $\pi:D(L)\to P(L)$ is onto. Surjectivity uses
  `Components.Model.comparison_surjective` for the base-changed model
  `Components.Model.extend` over the algebraically closed field $L$.
* `neutral_D_iff`: for $c\in D(L)$, the image of $c$ in $Q(L)$ lies in
  $D^\circ(L)$ if and only if $\pi(c)=1$.
* `neutral_geo`: for $g\in G(L)$, $g$ commutes with $x$ if and only if
  $q(g)\in D^\circ(L)$. If $g\in C(L)$, then, $C$ being connected, the map
  $C\to D$ induced by $q$ factors through $D^\circ$ (`factor`,
  `factor_identityComponentι`, `fullCentralizerMap_comp`). Conversely, if
  $q(g)\in D^\circ(L)$, then $g$ lies in $q^{-1}(D^\circ)$ (`range_descendantι`),
  which is $C^\circ$ by the hypothesis `HN`.

## The commutator and the label

For $g\in G(L)$ put $\operatorname{comm}(g)=g^{-1}\bar x g\bar x^{-1}$. If
$q(g)\in D(L)$, then $q(\operatorname{comm}(g))$ is the commutator of $q(g)$
with $\bar y$, which is trivial, so $\operatorname{comm}(g)\in i(Z(L))$
(`comm_mem`). Hence $\operatorname{comm}(g)$ is central and
$\operatorname{comm}(gh)=\operatorname{comm}(g)\operatorname{comm}(h)$ for every
$h$ (`comm_mul`).

A *lift* of $d\in P(F)$ (`Lift`) is a pair $c\in D(L)$, $g\in G(L)$ with
$\pi(c)=\bar d$ and $q(g)=c$ in $Q(L)$; lifts exist by the two surjectivity
results (`lift_exists`). The basic comparison is `comm_eq_iff`: for pairs
$(c_1,g_1)$, $(c_2,g_2)$ with $q(g_k)=c_k$,

$$
 \operatorname{comm}(g_1)=\operatorname{comm}(g_2)
 \iff \pi(c_1)=\pi(c_2).
$$

Indeed $\operatorname{comm}(g_2)=\operatorname{comm}(g_1)\operatorname{comm}(g_1^{-1}g_2)$,
and $\operatorname{comm}(g_1^{-1}g_2)=1$ means that $g_1^{-1}g_2$ commutes with
$\bar x$, which by `neutral_geo` and `neutral_D_iff` means
$\pi(c_1^{-1}c_2)=1$. In particular all lifts of $d$ have the same commutator
(`comm_eq_of_lift`).

If $(c,g)$ is a lift of $d$, so is $(\sigma c,\sigma g)$ for every
$\sigma\in\operatorname{Gal}(L/F)$ (`lift_conj`), so
$\sigma(\operatorname{comm}(g))=\operatorname{comm}(\sigma g)=\operatorname{comm}(g)$.
By `descend` there is $w\in G(F)$ with $\bar w=\operatorname{comm}(g)$. Its
image in $Q(F)$ is trivial, since $q(\operatorname{comm}(g))=1$ and $Q$ is
affine, so $w=i(z)$ for some $z\in Z(F)$ by `CentralQuotient.kernel`
(`exists_label`). The element $z$ is unique because $i$ is a closed immersion
and $G$ is affine (`bar_map_injective`). This defines `label`, characterized by

$$
 i(\operatorname{label}(d)) = \operatorname{comm}(g)\quad\text{in } G(L)
 \text{ for every lift } (c,g)\text{ of } d
$$

(`label_spec`, `label_eq`).

## The isomorphism

* `labelHom`: the label is multiplicative, since products of lifts are lifts
  and the commutator is multiplicative on them.
* `labelHom_injective`: if the label of $d$ is trivial and $(c,g)$ is a lift,
  then $g$ commutes with $\bar x$, so $\bar d=\pi(c)=1$ and $d=1$, as $P$ is
  affine.
* `mem_extended_iff`: $z\in Z(F)$ lies in `extendedClassStabilizer` if and only
  if $\operatorname{comm}(g)=i(\bar z)$ for some $g\in G(L)$. This transports the
  conjugacy of the base-changed points along `eps` (`isConj_eps_iff`). Hence
  labels lie in the extended stabilizer (`label_mem`).
* `labelHom_surjective`: let $\operatorname{comm}(g)=i(\bar z)$. Since $q\circ i$
  is trivial (`map_q_map_i`), $q(g)$ commutes with $\bar y$, so $q(g)=c$ for
  some $c\in D(L)$. For every $\sigma$,
  $\operatorname{comm}(\sigma g)=\sigma(i(\bar z))=\operatorname{comm}(g)$, and
  `comm_eq_iff` gives $\sigma(\pi(c))=\pi(c)$. By `descend`, applied to the affine
  group $P$, $\pi(c)=\bar d$ for some $d\in P(F)$; then $(c,g)$ is a lift of
  $d$ and the label of $d$ is $z$.

`labelEquiv` is the resulting isomorphism from `StableComponents` $=P(F)$ onto
`extendedClassStabilizer`.

## The three assertions

* The formula (`labelEquiv_formula`): given points $c$ of $D_L$ and $g$ of
  $G_L$ satisfying the two hypotheses of the statement, `eps` turns them into a
  lift $(\varepsilon(c),\varepsilon(g))$ of $d$. Here the projection of the
  extended model `(P.extend L).proj` is by definition the base change of
  $\pi$. Applying the injective map `eps G` to the asserted equation reduces it
  to `label_spec`.
* Rational representatives (`labelEquiv_range`): by
  `Components.Model.range_comparison`, the image of `componentMap` is the image
  of $\pi:D(F)\to P(F)$. If $d=\pi(c_0)$ with $c_0\in D(F)$, choose $g_0\in G(F)$
  with $q(g_0)=c_0$ (`CentralQuotient.surjective`). Then
  $(\bar c_0,\bar g_0)$ is a lift of $d$, so
  $i(\operatorname{label}(d))=g_0^{-1}xg_0x^{-1}$ already in $G(F)$
  (`comm_bar`, `bar_injective`), which is membership in `classStabilizer`.
  Conversely, if $g_0^{-1}xg_0=i(z)x$ with $g_0\in G(F)$ and $z$ the label of
  $d$, then $q(g_0)$ commutes with $y$, so $q(g_0)=c_0$ for some $c_0\in D(F)$
  (`mem_full_rat`). Then $\operatorname{comm}(\bar g_0)=i(\bar z)=\operatorname{comm}(g)$
  for a lift $(c,g)$ of $d$, and `comm_eq_iff` gives $\overline{\pi(c_0)}=\bar d$,
  hence $\pi(c_0)=d$.
* The order equality is `Nat.card_congr` applied to `labelEquiv`.

No rational point of $P$ is assumed to have a rational lift to $D$: the label
is defined through geometric lifts and Galois descent.
