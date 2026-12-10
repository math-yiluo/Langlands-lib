# Stalks of the restriction of an étale sheaf along an étale morphism

The module `Langlands.Geometry.EtaleRestrictionStalk` compares stalks at geometric points
(`Scheme.pointSmallEtale`) before and after restriction along an étale morphism
(`EtalePullback.restriction`).

Fix an étale morphism \(f : Y \to X\), a separably closed field \(\Omega\) and a geometric point
\(t : \operatorname{Spec}\Omega \to Y\).

- `elementsMap f t` sends an étale neighbourhood \((V, v)\) of \(t\) (an étale \(Y\)-scheme \(V\)
  with a lift \(v\) of \(t\)) to the étale neighbourhood \((V, v)\) of \(t \circ f\), with \(V\)
  regarded as an étale \(X\)-scheme through \(f\) (`EtalePullback.siteMap f`).
- `basePullback f W` is the étale \(Y\)-scheme \(W \times_X Y\) attached to an étale \(X\)-scheme
  \(W\), `basePullbackFst f W` is its projection to \(W\), and `basePullbackPoint f t d` is the
  lift of \(t\) to \(W \times_X Y\) induced by a neighbourhood \(d = (W, w)\) of \(t \circ f\).
- The instance `elementsMap_initial` says that `elementsMap f t` is initial. Every neighbourhood
  \(d\) of \(t \circ f\) receives a map from the image of \(W \times_X Y\). Two maps from the
  image of a neighbourhood \(c\) of \(t\) to \(d\) give two maps from \(c\) to
  \(W \times_X Y\). The category of neighbourhoods of \(t\) is cofiltered, so these two maps
  are equalized by some map into \(c\). Composing with the projection to \(W\), the same map
  equalizes the original two. Mathlib's `Functor.initial_of_exists_of_isCofiltered` then
  applies.
- `restrictionSheafFiberIso f t A` is the natural isomorphism
  `EtalePullback.restriction f A ⋙ (Scheme.pointSmallEtale t).sheafFiber ≅
  (Scheme.pointSmallEtale (t ≫ f)).sheafFiber`, for any coefficient category `A` with colimits
  of size `u`. A stalk is a colimit over the opposite of the category of neighbourhoods. Since
  `elementsMap f t` is initial, the colimit over the neighbourhoods of \(t\) agrees with the
  colimit over those of \(t \circ f\) (`Functor.Final.colimIso`). The isomorphism is the identity
  on sections over a neighbourhood: `toPresheafFiber_restrictionSheafFiberIso_hom` records this.
- `nonempty_sheafFiber_iso_of_restriction_iso`: let \(F\) be an étale sheaf of \(R\)-modules on
  \(Z\), and \(U \to Z\) étale with an isomorphism from the restriction of \(F\) to \(U\) onto
  the constant sheaf with value \(M\). If a geometric point \(s\) of \(Z\) has its image in the
  image of \(U\), then the stalk of \(F\) at \(s\) is isomorphic to \(M\). The proof lifts \(s\)
  to a geometric point \(l\) of \(U\) (`Scheme.exists_fac_of_etale_of_isSepClosed`), applies
  `restrictionSheafFiberIso` at \(l\) and uses the stalk of a constant sheaf
  (`GrothendieckTopology.Point.sheafFiberConstantSheafIso` from the `weil-conjectures` package).

## Mathematical origin

These are standard facts about stalks of étale sheaves at geometric points (see Milne, *Étale
Cohomology*, Chapter II, `milne-1980-etale-cohomology`). The stalk at a geometric point is
the colimit over its étale neighbourhoods. An étale neighbourhood of a geometric point of an
étale \(X\)-scheme \(Y\) is an étale neighbourhood of its image in \(X\), and these are cofinal.
The module proves the special case it needs for étale sheaves of modules on the small étale
site of a scheme.
