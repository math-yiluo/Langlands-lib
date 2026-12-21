# The global setting and realizations of global endoscopic data

This module fixes the data of Arthur, *A stable trace formula I* (J. Inst. Math.
Jussieu 1, 2002), §4, pp. 52–58, for the ordinary (untwisted) stabilization over a number
field $F$, and defines what it means for a dual global endoscopic datum to be
realized by an actual quasi-split group over $F$.

## The setting

A term `S : Setting F` consists of:

* a global K-group `S.G : GlobalKGroup F` (Arthur §4, pp. 52–53: a multiple group
  over $F$ with a local product structure) and a quasi-split inner twist
  `S.twist : GlobalQuasiSplitTwist S.G`, whose star component is the connected
  quasi-split group $G^*$;
* a Weil-type topological group $W$ with a continuous homomorphism
  `projection : W → Gal(F̄/F)` of dense image, local Weil-type groups
  $W_v$ with continuous `localProjection v : W_v → Gal(F̄_v/F_v)` of dense image, and
  continuous localization maps `localization v : W_v → W`. The field `commutes`
  says that projecting a localized element to $\mathrm{Gal}(\bar F/F)$ agrees with
  restricting its image in $\mathrm{Gal}(\bar F_v/F_v)$ along the closure
  embedding $\bar F\to\bar F_v$ of the localization of the K-group at $v$
  (`(S.G.localization v).closure.res`). The choice $W=\mathrm{Gal}(\bar F/F)$
  with identity projection is allowed, as is the global Weil group;
* the Galois form `galoisL` of the L-group of $G^*$, a matrix L-group
  $\widehat G\subset\mathrm{GL}_n(\mathbb C)\times\mathrm{Gal}(\bar F/F)$, with a
  dual model `dualModel : DualModel F G* galoisL`
  (`Langlands.Stabilization.Elliptic.DualModel`: coherent dual embeddings of the
  maximal tori of $G^*$ identifying roots with coroots and the Galois actions),
  and dual models `localDualModel v` of the local quasi-split forms
  $G^*_v$ for the restriction of `galoisL` to $\mathrm{Gal}(\bar F_v/F_v)$.

`S.L` is the Weil form ${}^LG=\widehat G\rtimes W$, the pullback of `galoisL`
along the projection; `S.dual` is the ambient dual group $\widehat G$, and
`dual_eq_galois` records that it is the dual group of the Galois form.
`S.Datum` is `GlobalStandardEndoscopicDatum S.L S.localization`: ordinary global
endoscopic data $(\mathcal G',s')$ in the sense of Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §2.1, (2.1.1)–(2.1.4a), for trivial
$\theta$ and $a$, localized along the given maps $W_v\to W$.

`S.IsOrdinary` is the ordinary group case: the K-group has a single component,
so it is the connected group $G$ itself in Arthur's K-group conventions
(p. 53: a connected group is the component of a K-group, unique up to weak
isomorphism). The module `Langlands.Endoscopy.Global.EllipticData` proves that
then every localization $G_v$ has a single component as well.

## Realizations

A term `R : Realization D` of a datum `D : S.Datum` consists of:

* a component `R.group : Component F` (a connected reductive group with its
  derived group and simply connected cover) whose group $G'$ is quasi-split
  (`quasiSplit`);
* the Galois form of the L-group of $G'$, a subgroup `galoisGroup` of
  $\mathrm{GL}_n(\mathbb C)\times\mathrm{Gal}(\bar F/F)$ with the same $n$, whose
  fibre over $1$ is connected (`connected`) and equal to $\widehat G'$, the dual
  group of `D` (`dual_eq`);
* `outer`: for every element $(g,w)$ of $\mathcal G'$ there is an element $(g',
  \pi(w))$ of the Galois form and $h\in\widehat G'$ such that conjugation by
  $g$ and by $g'h$ agree on $\widehat G'$. Thus the action of $W$ on
  $\widehat G'$ through $\mathcal G'$ is, modulo inner automorphisms of
  $\widehat G'$, the Galois action of the L-group of $G'$ inflated along
  $W\to\mathrm{Gal}(\bar F/F)$: the based root datum of $G'$ with its Galois
  action is the one prescribed by the datum (Kottwitz–Shelstad (2.1.4b);
  Langlands–Shelstad, *On the definition of transfer factors*, (1.2));
* `dualModel : DualModel F G' R.galoisL`, identifying the maximal tori of $G'$
  with their dual tori in $\widehat G'$, and `localDualModel v`, doing the same
  for the base change $G'_v$ of $G'$ to $F_v$ with the restricted L-group.

`R.galoisL` is the matrix L-group of $G'$ and `R.localGroup v` the base change
$G'_v$. `R.dual_le` proves $\widehat G'\subseteq\widehat G$, from `dual_eq` and
the inclusion of $\mathcal G'$ in ${}^LG$.

The dual models connect the ambient dual group $\widehat G$ and its local
restrictions to the actual groups $G^*$, $G^*_v$, $G'$ and $G'_v$; the inner forms
enter through the frames of the local quasi-split twists, used in
`Langlands.Endoscopy.Global.Image`.
