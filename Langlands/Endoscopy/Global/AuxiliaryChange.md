# Morphisms of auxiliary data and change of auxiliary data

This module compares choices of [auxiliary data with a quasi-split extension](QuasiSplitAuxiliary.md),
`Realization.QuasiSplitAuxiliary R`, for a realized global endoscopic datum, following
Arthur, *A stable trace formula I* (J. Inst. Math. Jussieu 1, 2002), §4, p. 58, and
Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278, 1987), §4.4.
Two choices $(\widetilde G'_1,\widetilde\xi'_1,\widetilde\lambda'_1)$ and
$(\widetilde G'_2,\widetilde\xi'_2,\widetilde\lambda'_2)$ are compared through a third one that
maps to both, the fibre product $\widetilde G'_1\times_{G'}\widetilde G'_2$.

## The Weil form and the L-embedding

`weilL A` is the Weil form ${}^L\widetilde G'$ of the L-group of $\widetilde G'$, the Galois
form `A.galoisL` inflated along the projection $W\to\mathrm{Gal}(\bar F/F)$ of the setting.
`embedding_mem` proves that $\widetilde\xi'$ takes values in it, and `lEmbedding A` is
$\widetilde\xi'$ as a homomorphism $\mathcal G'\to{}^L\widetilde G'$.

## Morphisms

A morphism `φ : Hom A B` of auxiliary data of the same realization consists of the following.

* `map`: a homomorphism $\widetilde G'_A\to\widetilde G'_B$ over $G'$ (`projection_comp`).
* `kernelMap`: a homomorphism $\widetilde C'_A\to\widetilde C'_B$ of the kernels, compatible
  with `map` (`kernel_comp`).
* `lmap`: a continuous homomorphism ${}^L\widetilde G'_B\to{}^L\widetilde G'_A$ of the Weil
  forms that is the identity on the $W$-coordinate (`lies_over`), with
  $\widetilde\xi'_A=\texttt{lmap}\circ\widetilde\xi'_B$ (`embedding_comp`).
* `dual`: on dual tori `lmap` is dual to `map`. There are maximal tori
  $\widetilde T'_A$, $\widetilde T'_B$ (`AlgebraicFundamentalGroup.Choice`) and a map of tori
  $f:\widetilde T'_A\to\widetilde T'_B$ that is the restriction of `map`. On the image of the
  dual torus $\widehat{\widetilde T}{}'_B$ under the dual model, `lmap` is the dual
  $\widehat{\widetilde T}{}'_B\to\widehat{\widetilde T}{}'_A$ of $f$ (`Elliptic.dualPullback`),
  followed by the dual model of $\widetilde G'_A$.
* `character_comp`: $\widetilde\lambda'_A=\widetilde\lambda'_B\circ\texttt{kernelMap}$ on
  $\widetilde C'_A(\mathbb A)$.

`Hom.localMap φ v` is the induced homomorphism
$\widetilde G'_A(F_v)\to\widetilde G'_B(F_v)$ on the local groups.
`Hom.localMap_projection` proves that it lies over $G'(F_v)$: composing it with
`B.localProjectionPoints v` gives `A.localProjectionPoints v`. The proof composes the base
change of `projection_comp` with the identifications of the local groups. It uses
`rationalPoints_map_map`, which says that the map on rational points of a composite of
homomorphisms of group schemes over a field is the composite of the maps.

## Domination and existence

The module states two results and does not prove them.

* `DominationStatement`: any two auxiliary data $A$, $B$ of a realization are dominated by a
  third $C$, with morphisms $C\to A$ and $C\to B$. Moreover, $C$ can be taken unramified outside
  every finite set of places outside which both $A$ and $B$ are unramified. In the source,
  $C$ is the fibre product $\widetilde G'_A\times_{G'}\widetilde G'_B$ with kernel
  $\widetilde C'_A\times\widetilde C'_B$, the L-embedding induced by
  $(\widetilde\xi'_A,\widetilde\xi'_B)$ and the character
  $\widetilde\lambda'_A\otimes\widetilde\lambda'_B$.
* `ExistenceStatement`: every realization admits auxiliary data. Let $V$ be a finite set of
  places such that the datum is unramified outside $V$ (`Setting.IsUnramifiedOutside`) and
  the local groups $G'_v$ are unramified at the finite places outside $V$. Then the auxiliary
  data can be chosen unramified outside $V$ (`Realization.QuasiSplitAuxiliary.IsUnramifiedOutside`).
  This is Langlands–Shelstad §4.4 and its global analogue in §6.2, as used by Arthur on p. 58.

This module does not compare the transfers attached to different auxiliary data.
