# Central multiplication on the ordinary indices of a stable class: the proof

`Langlands.Stabilization.Geometric.regularOrbitTranslation` proves
[`RegularOrbitTranslationStatement`](RegularOrbitTranslation.md). Let $z$
be a rational point of the global centre $Q$ that is bounded outside $S$, and
let $\delta$ be a strongly regular stable class. The proof shows that
translation by $z$ maps ordinary orbital classes to ordinary orbital classes,
with inverse translation by $z^{-1}$. It then takes $\delta'$ to be the image
of $\delta$ and checks the five conditions of a strongly regular stable class.

## Central points on one component

Fix a field $k$ of characteristic zero, a multiple group $M$ over $k$ and a
centre $C$ of $M$. Write $c = C.\mathrm{onPoints}\ i\ z$ for the image of a
rational central point in the component $G_i$.

* `Centre.semisimple_onPoints`: $c$ is semisimple. The centre $C.Z$
  embeds as the scheme-theoretic centre of the connected reductive group
  $G_i$, so `centerMultiplicativeType` shows that it is of multiplicative
  type. For a matrix representation $\rho$ of $G_i$, the matrix of $c$ is the
  matrix of $z$ under the restricted representation $\rho\circ C.\mathrm{embed}\ i$.
  `SemisimplePoints.isSemisimple_of_isMultiplicativeType` makes that matrix
  semisimple after extending scalars to an algebraic closure.
  `MatrixRepresentation.affineMatrix_naturality` brings it back to $k$. The
  argument follows `CentralTorus.semisimple_embed` in
  `Langlands.Stabilization.Geometric.Descent.JordanPart`, replacing the torus by
  the full centre.
* `Centre.semisimple_mul` and `Centre.hasSemisimplePart_mul`: if $s$ is
  semisimple, so is $cs$. If $s$ is the semisimple part of $x$, then $cs$ is
  the semisimple part of $cx$. These follow from
  `Component.Semisimple.mul_of_commute` and
  `Component.HasSemisimplePart.mul_central`, since $c$ commutes with every
  rational point (`Centre.commute_onPoints`).
* `Centre.pointCentralizer_mul`: the centralizer functors of $cx$ and $x$
  coincide. On a test $T$, the point $c$ pulled back to $T$ lies in the centre
  functor (`Centre.mem_center_onPoints`). So $g(cx) = (cx)g$ reduces to
  $gx = xg$ by cancelling $c$.
* `Centre.stronglyRegular_mul`: strong regularity is preserved. The full
  centralizers of $cx$ and $x$ are closed subgroups with equal images, so
  `IsClosedSubgroup.sourceIsoOfRangeEq` identifies them. `IsTorus.of_iso`
  then carries the torus property across.
* `Centre.isConj_comp_mul_iff`: for a point $a$ of a test over the base and
  any $t$, $a^*(cx)$ is conjugate to $t\cdot a^*(cx)$ exactly when $a^*x$ is
  conjugate to $t\cdot a^*x$. Here $a^*c$ is central, and the general lemma
  `isConj_mul_left_of_central` says that conjugacy in a group is unchanged by
  multiplying both sides on the left by a central element.

## Translation of points and of classes

In `GlobalCentre`, translation of $x \in G(S)$ multiplies the point at each
place $v \in S$ by the local image of $z$ in the component $x_1(v)$. This is
`Q.localCentre v` applied to `Q.rationalAt v z`, so the component lemmas apply
place by place.

* `translatePoint_inv_cancel` and `translatePoint_cancel_inv`: translation
  by $z^{-1}$ inverts translation by $z$. Both follow from
  `translatePoint_mul` and `translatePoint_one`.
* `regularModTorus_translatePoint`: `RegularModTorus` is preserved. At each
  place, strong regularity comes from `Centre.stronglyRegular_mul`. The
  geometric-conjugacy clause for the translate reduces to the clause for $x$
  by `Centre.isConj_comp_mul_iff`, applied with the geometric point and the
  torus translate in the definition.
* `translate_mem_semisimpleClasses`: the image of a semisimple class
  $\mathrm{orbit}\ j\ s$ is $\mathrm{orbit}\ j\ (z_j s)$, by
  `GlobalCentre.translatePoint_orbit`. Here $z_j$ lies in the height domain
  by `atIndices_mem_domain`. The new representative is semisimple at every
  place. For the character condition, suppose a torus point $t$ and $h$ in the
  height domain satisfy $t\cdot z_j s = h (z_j s) h^{-1}$. Since $z_j$ commutes
  with everything (`commute_atIndices`), cancelling it gives
  $t s = h s h^{-1}$. The original condition then gives $\zeta(t) = 1$.
* `translate_hasSemisimpleClass`: if $c = \mathrm{orbit}\ j\ x$ has semisimple
  class $d = \mathrm{orbit}\ j\ s$, then the images are
  $\mathrm{orbit}\ j\ (z_j x)$ and $\mathrm{orbit}\ j\ (z_j s)$. At each
  place, `Centre.hasSemisimplePart_mul` makes the second the semisimple class
  of the first.
* `translateOrbital` sends an ordinary orbital class $c$ to the image of $c$
  under translation by $z$, with the semisimple class supplied by the two
  previous lemmas. `translateOrbitalEquiv` is the resulting permutation of
  the ordinary orbital classes. Its inverse is translation by $z^{-1}$, by
  `Set.image_image` and the cancellation lemmas.

## The new stable class

Let $e$ be `translateOrbitalEquiv z`. The class $\delta'$ has orbits
$e(\delta.\mathrm{orbits})$, a nonempty finite set.

* Regularity: a point of $e(c)$ is a translate of a point of $c$, so it is
  regular by `regularModTorus_translatePoint`.
* Relatedness: translates of related points are related, by
  `GlobalCentre.stableRelated_translatePoint`.
* Completeness: suppose a translate of $x \in c \in \delta$ is stably related
  to $y'$ in an ordinary class $d'$. Translating both points by $z^{-1}$ shows
  that $x$ is stably related to a point of $e^{-1}(d')$. Completeness of
  $\delta$ puts $e^{-1}(d')$ in $\delta$, so $d'$ lies in
  $e(\delta.\mathrm{orbits})$ by `Finset.mem_map_equiv`.

The required bijection of index sets is $e$ restricted to $\delta$
(`Equiv.subtypeEquiv` with `Finset.mem_map'`). By construction it sends each
underlying set $c$ to its translate by $z$.
