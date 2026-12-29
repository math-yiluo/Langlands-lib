# Transport of strongly regular representatives along isomorphisms

Let $F$ be a field and $\varphi\colon G\xrightarrow{\sim}H$ an isomorphism
of group schemes over $F$. This module transports a
[`StrongRepresentative`](RegularTransfer.md) from $G$ to $H$ with its
geometric conjugacy class. The representative includes a maximal torus,
derived subgroup and simply connected cover, a rational point $t$ of
the torus, ellipticity, and a proof that the torus inclusion represents
the centralizer of the image of $t$. Transport uses a choice of cover
data on $H$ and a proof of ellipticity for the resulting choice of torus.

## Centralizers

`isRepresentedBy_pointCentralizer_comp_iso` holds over any base scheme,
for an isomorphism $\varphi\colon G\xrightarrow{\sim}G'$ of group schemes.
If the centralizer of a point $x$ of $G$ is represented by a monomorphism
$i\colon T\to G$, then the centralizer of $\varphi(x)$ in $G'$ is
represented by $\varphi\circ i$ (the composite `i ≫ φ.hom`). The composite
is a monomorphism because $\varphi$ is an isomorphism. On points over
each test scheme, $i(y)$ commutes with $x$, so $\varphi(i(y))$ commutes
with $\varphi(x)$ by `MonObj.mul_comp`. Conversely, if $c$ commutes with
$\varphi(x)$, then $\varphi^{-1}(c)$ commutes with $x$. Thus
$\varphi^{-1}(c)=i(y)$ for some $y$, and $c=\varphi(i(y))$.

## Choices and preimage tori

* `Choice.withTorus c T i hi` keeps the derived subgroup, the cover and
  the covering data of a choice `c` and replaces its maximal torus by a
  maximal torus `i : T ⟶ G`.
* `isIso_scToTorus_of_isIso` shows that if the composite of the covering map with
  the derived inclusion is an isomorphism, then the projection
  `Choice.scToTorus` from the preimage torus to the maximal torus is an
  isomorphism. The projection is the second projection of a pullback
  along that composite (`subgroupIntersectionSnd`), and a pullback of an
  isomorphism is an isomorphism. The inverse is written in the additive
  notation of commutative group schemes.

## Representatives

* `rationalPoints_map_comp_iso` shows that pushing a rational point along
  `i ≫ φ.hom` is pushing it along `i` and then along $\varphi$.
* `StrongRepresentative.transport r φ c he` is the representative of $H$
  with the torus of `r`, the inclusion `r.a.inclusion ≫ φ.hom` (maximal
  by `IsMaximalTorus.comp_iso`), the cover data of the given choice `c`
  of $H$ and the same rational point `r.t`. The argument `he` gives
  ellipticity for this torus with the cover data of `c`.
  The centralizer field is `isRepresentedBy_pointCentralizer_comp_iso`
  rewritten with `rationalPoints_map_comp_iso`.
* `StrongRepresentative.transport_element` shows that the rational element of the
  transported representative is the image of the element of `r` under
  $\varphi$.

## Geometric classes

* `affinePointsMap A φ` is the group homomorphism
  $G(A)\to H(A)$ given by composition with a homomorphism
  $\varphi\colon G\to H$, for an $F$-algebra $A$.
  `affinePointsMap_iso_symm` says that for an isomorphism, `φ.hom` after
  `φ.inv` is the identity on $H(A)$.
* `extendSection_map` says that extending a rational point to $A$ commutes with
  pushing it along $\varphi$.
* `GeometricClass.map φ` sends a conjugacy class of
  $G(\overline F)$ to the class of its image in $H(\overline F)$
  (`ConjClasses.map`), and `GeometricClass.map_iso_symm` shows that
  `map φ.hom ∘ map φ.inv` is the identity.
* `StrongRepresentative.stable_transport` shows that the geometric class of the
  transported representative is the image of the geometric class of `r`
  under `GeometricClass.map φ.hom`, by `transport_element` and
  `extendSection_map`.
