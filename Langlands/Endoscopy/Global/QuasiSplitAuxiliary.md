# Quasi-split auxiliary central extensions and L-embeddings of realized endoscopic data

This module records the auxiliary data that Arthur attaches to a realized global endoscopic
datum in *A stable trace formula I* (J. Inst. Math. Jussieu 1, 2002), §4, p. 58, after
Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278, 1987), §4.4
(passage to central extensions) and its global analogue in §6.
A realization `R : Realization D` of a datum `D : S.Datum` of a setting `S : Setting F`
(module `Langlands.Endoscopy.Global.Setting`) provides a quasi-split group $G'$ over the
number field $F$ whose L-group action is prescribed by $D$. In general the group
$\mathcal G'$ of the datum is not an L-group, and Arthur replaces $G'$ by a central extension
$$1\to\widetilde C'\to\widetilde G'\to G'\to 1$$
by an induced torus $\widetilde C'$, with $\widetilde G'_{\rm der}$ simply connected, together
with an L-embedding $\widetilde\xi':\mathcal G'\to{}^L\widetilde G'$ and a character
$\widetilde\lambda'$ of $\widetilde C'(\mathbb A)/\widetilde C'(F)$. For a central induced
torus $Z$ of $G$ and an automorphic character $\zeta$ of $Z$, the target character on the
inverse image $\widetilde Z'$ of $Z$ in $\widetilde G'$ is
$\widetilde\zeta'=\widetilde\lambda'\cdot(\zeta\circ p)$, where $p:\widetilde Z'\to Z$ is the
projection and $\widetilde\lambda'$ is extended from $\widetilde C'$ to $\widetilde Z'$.

The groups are the Library's group schemes with local models
(`Langlands.Stabilization.Geometric`): `GlobalKGroup F`, `GlobalCentralExtension`,
`GlobalCentralTorus` and its automorphic characters `GlobalCentralTorus.Character`
(module `Langlands.Stabilization.Geometric.CentralCharacter`).

## Connected groups inside K-families

Arthur's K-group convention (*A stable trace formula I*, pp. 52–53) keeps the
inner forms indexed by the image of the cohomology of the simply connected
cover. In particular a real place can have several components. Selecting the
connected group in §4, p. 58, amounts to choosing an index. Requiring a singleton
family would force that image to be trivial by `Frame.IsK`. The elementary
lemma `subsingleton_localIndex` in `Auxiliary` addresses the special case of a
singleton family, using the bijection between global indices and tuples of
local indices. This hypothesis does not enter the auxiliary data.

## The structure `Realization.QuasiSplitAuxiliary`

The [auxiliary data `Realization.Auxiliary`](Auxiliary.md) do not require a witness of
quasi-splitness of the extension group. Here `quasiSplit` supplies that witness; it is not
derived from the other fields. For `R : Realization D`, a term `A : R.QuasiSplitAuxiliary`
consists of the following.

* `base` is the full global K-group with its local models and integral subgroups.
  `baseIso` identifies the component at `baseIndex` with the realizing group `R.group.G`.
  The designated component `index` of `H` maps there by `index_base`.
* `H` and `extension : GlobalCentralExtension H base`: the group $\widetilde G'$ and the
  central extension $\widetilde G'\to G'$. Its kernel `extension.globalKernel` is the central
  induced torus $\widetilde C'$ with its local models.
* `simplyConnected`: on every component the simply connected cover of the derived group is an
  isomorphism, so $\widetilde G'_{\rm der}$ is simply connected.
* `quasiSplit`: $\widetilde G'$ is quasi-split over $F$. It is a central extension of the
  quasi-split group $G'$ by a torus, and the preimage of a Borel subgroup of $G'$ defined over
  $F$ is a Borel subgroup of $\widetilde G'$; the structure records this as a field.
* `galoisL` and `dualModel`: the Galois form of the L-group of $\widetilde G'$, with a dual
  model (`Langlands.Stabilization.Elliptic.DualModel`) of each component.
  `localDualModel` uses the designated local component and the L-group restricted
  along the ambient map of Galois groups. `baseClosure` and `closure` identify the
  choices of algebraic closures used for localization with the ambient ones.
* `embedding`: the L-embedding $\widetilde\xi'$, a homomorphism from the group $\mathcal G'$
  of the datum (`D.datum.group`) to $\mathrm{GL}_n(\mathbb C)\times W$. It is `continuous`
  and `injective`. By `lies_over`, it is the identity on the $W$-coordinate. By `mem`, its
  first coordinate together with the image of the $W$-coordinate in the absolute Galois group
  lies in the Galois form, so $\widetilde\xi'$ takes values in the Weil form
  ${}^L\widetilde G'$ inflated along the projection $W\to\mathrm{Gal}(\bar F/F)$.
* `dual`: on $\widehat G'$ the embedding is dual to the projection
  $\widetilde G'\to G'$. At the designated component there are maximal tori
  $\widetilde T'$ of $\widetilde G'$ and $T'$ of $G'$ (`AlgebraicFundamentalGroup.Choice`), and a map of
  tori $f:\widetilde T'\to T'$ that is the restriction of the projection. For every point $z$
  of the dual torus $\widehat T'$ whose image $(z,1)$ lies in $\mathcal G'$, the first
  coordinate of $\widetilde\xi'(z,1)$ is the image of $z$ under the dual
  $\widehat T'\to\widehat{\widetilde T}{}'$ of $f$ (`Elliptic.dualPullback`), embedded in
  $\widehat{\widetilde G}{}'$ by the dual model.
* `kernelCharacter`: the character $\widetilde\lambda'$ of
  $\widetilde C'(\mathbb A)/\widetilde C'(F)$.

In Arthur's construction $\widetilde\lambda'$ is the character attached to $\widetilde\xi'$
by the Langlands correspondence for tori. This file records $\widetilde\lambda'$ as part of
the data and does not state that relation.

## Derived objects

* `imageIso` uses `index_base` and `baseIso` to identify the image component
  with $G'$. The map `projection` composes the designated component map with
  this identification. `quasiSplit_base` transports quasi-splitness through `baseIso`.
* `group` is the designated connected group. `localIndex v` is the image of
  `index` under localization and `localTarget v` is the corresponding local
  component. `localIndex_base` identifies its image under the local extension
  with the localization of `baseIndex`.
  `localIso v` identifies the base change of $\widetilde G'$ to $F_v$ with $\widetilde G'_v$.
* `localProjection v`: the projection $\widetilde G'_v\to G'_v$ of group schemes over $F_v$,
  where $G'_v$ is `R.localGroup v`. `localProjectionPoints v` is the induced homomorphism
  $\widetilde G'(F_v)\to G'(F_v)$.
* `IsImage v y' j y`: a point $y'$ of $\widetilde G'(F_v)$ is a strongly $G$-regular image of
  the point $y$ of the local component $G_{v,j}(F_v)$ when its projection to $G'(F_v)$ is,
  in the sense of `Realization.IsImage` (module `Langlands.Endoscopy.Global.Image`).
* `KernelPoints`: the adelic points $\widetilde C'(\mathbb A)$.

## Unramified places

`IsUnramifiedAt v` at a finite place $v$ requires the following.

1. The local group $\widetilde G'_v$ is unramified: quasi-split over $F_v$ and split over the
   maximal unramified extension (`IsUnramifiedGroup`, module
   `Langlands.Endoscopy.Global.EllipticData`).
2. The local model of $\widetilde C'$ at $v$ is unramified.
3. The chosen integral subgroup $\widetilde K'_v$ of $\widetilde G'(F_v)$ is hyperspecial: it
   is the group of integral points of a reductive integral model of $\widetilde G'_v$ over the
   ring of integers of $F_v$.
4. The local extension map sends $\widetilde K'_v$ onto the chosen integral subgroup $K'_v$
   of $G'(F_v)$.
5. Every element $w$ of the inertia subgroup at $v$ has a lift in $\mathcal G'$ over the
   localization of $w$ whose image under $\widetilde\xi'$ acts trivially on
   $\widehat{\widetilde G}{}'$ by conjugation.

`IsUnramifiedOutside A V` asks this at every finite place outside $V$.
`IsUnramifiedOutside.mono` proves that it persists when $V$ is enlarged. This file does not
treat the measures at unramified places.

## The inverse image of a central torus

For a central induced torus `Z : GlobalCentralTorus S.G` of $G$, a term
`C : A.Central Z` consists of the following.

* `embed`: a central closed embedding of $Z$ in $G'$ (fields `central` and `closed`). It is
  part of the data, and this file does not relate it to the embedding of the centre of $G^*$
  in $G'$ given by the datum.
* `torus`: the group $\widetilde Z'$ as a central induced torus of $\widetilde G'$ with its
  local models.
* `project`: the map $\widetilde Z'\to Z$. `inject`: the map
  $\widetilde C'\to\widetilde Z'$, compatible with the embeddings in $\widetilde G'$
  (`inject_embed`).
* `preimage` says that on the designated component the square formed by the embedding of $\widetilde Z'$, the
  projection to $Z$, the projection $\widetilde G'\to G'$ and the embedding of $Z$ is a
  pullback. `familyPreimage` requires corresponding pullbacks over central closed
  embeddings in the respective base components throughout the family.
* `extendedCharacter`: a character of $\widetilde Z'(\mathbb A)/\widetilde Z'(F)$ whose
  restriction to $\widetilde C'(\mathbb A)$ along `inject` is $\widetilde\lambda'$
  (`restricts`).

This file does not state that the extension of $\widetilde\lambda'$ is canonical.

`Central.localPoints_mem_center` proves that the points of the local model of $\widetilde Z'$
at $v$ are central in $\widetilde G'(F_v)$. This follows from the centrality of the local
torus.

`Central.IsTargetCharacter C ζ ζ'` states $\widetilde\zeta'(z)=\widetilde\lambda'(z)\,
\zeta(p(z))$ for all $z\in\widetilde Z'(\mathbb A)$, with $\widetilde\lambda'$ the extended
character. `IsTargetCharacter.unique` proves that at most one character satisfies it.
`IsTargetCharacter.localCharacter` gives the local form at a place $v$. On the local model
of $\widetilde Z'$, the restriction $\widetilde\zeta'_v$
(`GlobalCentralTorus.Character.localCharacter`) is the restriction of the extended character
times $\zeta$ composed with $p$ and the inclusion of the local points in the adelic points.
