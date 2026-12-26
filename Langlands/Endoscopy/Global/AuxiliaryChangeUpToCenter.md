# Morphisms of auxiliary data up to the centre

This module compares choices of [auxiliary data with a quasi-split extension](QuasiSplitAuxiliary.md),
`Realization.QuasiSplitAuxiliary R`, for a realized global endoscopic datum. The sources are
Arthur, *A stable trace formula I* (J. Inst. Math. Jussieu 1, 2002), and Langlands–Shelstad,
*On the definition of transfer factors* (Math. Ann. 278, 1987).

* Arthur §4, p. 58 fixes, for an elliptic endoscopic datum, a central extension
  $\widetilde G'\to G'$ and an L-embedding $\widetilde\xi':\mathcal G'\to{}^L\widetilde G'$.
  The character $\widetilde\lambda'$ of the kernel is obtained from the L-embedding.
* Arthur §4, pp. 63–64, has the local analogue. The group
  $H^1(W_{F_V},Z(\widehat{\widetilde G}{}'_V))$ acts simply transitively on the
  $Z(\widehat{\widetilde G}{}'_V)$-orbits of admissible embeddings $\widetilde\xi'_V$, and (4.5)
  describes how the transfer factor changes under this action.
* Arthur §6, p. 82 compares auxiliary data of a Levi subgroup through a common refinement,
  for instance the fibre product of the extensions.
* Langlands–Shelstad §4.4 constructs the central extension and its L-embedding, and describes
  how a change of the L-embedding by a central cocycle of the Weil group changes the
  character.

Two choices $(\widetilde G'_1,\widetilde\xi'_1,\widetilde\lambda'_1)$ and
$(\widetilde G'_2,\widetilde\xi'_2,\widetilde\lambda'_2)$ are compared through a third one that
maps to both. The proposed third one is the fibre product
$\widetilde G'_1\times_{G'}\widetilde G'_2$.

The namespace `Realization.QuasiSplitAuxiliary.UpToCenter` contains `Hom`
and `DominationStatement` for comparison up to the centre. In
[AuxiliaryChange](AuxiliaryChange.md), `Realization.QuasiSplitAuxiliary.Hom`
requires exact compatibility of the L-embeddings and equality of the kernel
characters under pullback.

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
  forms that is the identity on the $W$-coordinate (`lies_over`).
* `embedding_comp`: $\widetilde\xi'_A$ and $\texttt{lmap}\circ\widetilde\xi'_B$ differ
  pointwise by the centre of $\widehat{\widetilde G}{}'_A$. For every $x\in\mathcal G'$ there is
  an element $c(x)$ of the dual group $\widehat{\widetilde G}{}'_A$ (`A.galoisL.dual`) that
  commutes with every element of it and satisfies
  $\widetilde\xi'_A(x)=c(x)\,\texttt{lmap}(\widetilde\xi'_B(x))$ in the $\mathrm{GL}_n(\mathbb C)$
  coordinate. Both sides have the same $W$-coordinate by `lies_over`, so $c(x)$ is the ratio of
  the matrix coordinates.

  This condition is weaker than an exact equality
  $\widetilde\xi'_A=\texttt{lmap}\circ\widetilde\xi'_B$. It is also weaker than asking for a
  continuous cocycle $b$ of $W$ with values in the centre and
  $\widetilde\xi'_A(x)=b(\mathrm{pr}_W x)\,\texttt{lmap}(\widetilde\xi'_B(x))$: the field
  quantifies over $x\in\mathcal G'$, not over $W$. The two are related as follows. Suppose
  $\widetilde\xi'_A$ and $\texttt{lmap}\circ\widetilde\xi'_B$ agree on the kernel $\widehat G'$
  of $\mathcal G'\to W$. Then $c(xg)=c(x)$ for $g\in\widehat G'$, because both maps are
  homomorphisms. So $c(x)=b(\mathrm{pr}_W x)$ for a function $b$ of the $W$-coordinate. Since
  both maps are homomorphisms and $c$ is central, $b$ satisfies the cocycle relation
  $b(w_1w_2)=b(w_1)\,{}^{w_1}b(w_2)$, where $w_1$ acts on the centre by conjugation with any
  element of ${}^L\widetilde G'_A$ over $w_1$. If $b$ is continuous, the map
  $y\mapsto b(\mathrm{pr}_W y)\,\texttt{lmap}(y)$ is again a continuous homomorphism over $W$,
  by this cocycle relation. It agrees with `lmap` on elements with trivial $W$-coordinate,
  because $b(1)=1$, so it satisfies `dual` as well. Its composite with $\widetilde\xi'_B$ is
  exactly $\widetilde\xi'_A$. So a fixed standard L-map may
  need such a twist, and the twisted L-map gives exact composition. This is how Arthur §6,
  p. 82 proceeds. There the comparison map $\widetilde\varepsilon'_M$ is chosen with
  $\widetilde{\widetilde\xi}{}'_M=\widetilde\varepsilon'_M\circ\widetilde\xi'$, and
  $\widetilde\varepsilon'_M$ differs from the standard embedding by a 1-cocycle of $W_F$ with
  values in the centre.
* `dual`: on dual tori `lmap` is dual to `map`. There are maximal tori
  $\widetilde T'_A$, $\widetilde T'_B$ (`AlgebraicFundamentalGroup.Choice`) and a map of tori
  $f:\widetilde T'_A\to\widetilde T'_B$ that is the restriction of `map`. On the image of the
  dual torus $\widehat{\widetilde T}{}'_B$ under the dual model, `lmap` is the dual
  $\widehat{\widetilde T}{}'_B\to\widehat{\widetilde T}{}'_A$ of $f$ (`Elliptic.dualPullback`),
  followed by the dual model of $\widetilde G'_A$.

A morphism does not compare the characters $\widetilde\lambda'_A$ and $\widetilde\lambda'_B$.
The structure `QuasiSplitAuxiliary` places no condition linking its stored character to its
L-embedding, so the stored character can be changed alone. A condition
$\widetilde\lambda'_A=\widetilde\lambda'_B\circ\texttt{kernelMap}$ would then make two auxiliary
data with the same group and L-embedding and different characters have no common source. Here
is an example. Let $G'=\mathrm{PGL}_2$. Let $B$ have $\widetilde G'_B=\mathrm{GL}_2$ and the
trivial character of $\widetilde C'_B=\mathbb G_m$. Let $B'$ be the same data with the
character $|\cdot|^{it}$, $t\neq 0$. Every $\widetilde G'_C$ with simply connected derived
group that maps to $\widetilde G'_{B'}=\mathrm{GL}_2$ over $G'$ contains $-1\in\mathrm{SL}_2(F)$
in its kernel $\widetilde C'_C$, with image $-1$ in $\mathbb G_m$. So every kernel map
$k':\widetilde C'_C\to\mathbb G_m$ of a morphism $C\to B'$ is a nonzero rational character of
the torus $\widetilde C'_C$, and $|\cdot|^{it}\circ k'$ is a nontrivial character of
$\widetilde C'_C(\mathbb A)$. For any kernel map $k$ of a morphism $C\to B$, the pullback
$1\circ k$ is trivial. So no $\widetilde\lambda'_C$ satisfies both conditions, whatever the
two arrows are.

The canonical character of [KernelCharacter](KernelCharacter.md) is determined by the
L-embedding together with a natural map ${}^L\widetilde G'\to{}^L\widetilde C'$, through the
parameter of the L-embedding. So for the canonical character, the character cannot be changed
alone. A change of the character there comes with
a change of the L-embedding by a central cocycle, which `embedding_comp` allows through $c$.

`Hom.localMap φ v` is the induced homomorphism
$\widetilde G'_A(F_v)\to\widetilde G'_B(F_v)$ on the local groups.
`Hom.localMap_projection` proves that it lies over $G'(F_v)$: composing it with
`B.localProjectionPoints v` gives `A.localProjectionPoints v`. The proof composes the base
change of `projection_comp` with the identifications of the local groups. It uses
`rationalPoints_map_map`, which says that the map on rational points of a composite of
homomorphisms of group schemes over a field is the composite of the maps.

## Domination and existence

Both statements below are unproved. The existence statement belongs to
[AuxiliaryChange](AuxiliaryChange.md).

* `UpToCenter.DominationStatement`: any two auxiliary data $A$, $B$ of a realization are dominated by a
  third $C$, with morphisms $C\to A$ and $C\to B$. Moreover, $C$ can be taken unramified outside
  every finite set of places outside which both $A$ and $B$ are unramified. Arthur §6, p. 82
  uses the fibre product of the auxiliary extensions as a common refinement for auxiliary data
  of a Levi subgroup. The statement here is a generalization of that use, formulated for this
  Library: two arbitrary auxiliary data of a realization, and the unramified condition at every
  finite set of places at once. The sources do not state it in this form.

  The proposed witness is the fibre product
  $\widetilde G'_C=\widetilde G'_A\times_{G'}\widetilde G'_B$, with kernel
  $\widetilde C'_A\times\widetilde C'_B$. Its L-embedding is not the map $\xi_1$ of
  Langlands–Shelstad §4.4; it can be derived as follows. The projections
  $\widetilde G'_C\to\widetilde G'_A,\widetilde G'_B$ have dual embeddings of
  $\widehat{\widetilde G}{}'_A$ and $\widehat{\widetilde G}{}'_B$ into
  $\widehat{\widetilde G}{}'_C$. These extend to standard L-maps
  $\mathrm{std}_A:{}^L\widetilde G'_A\to{}^L\widetilde G'_C$ and
  $\mathrm{std}_B:{}^L\widetilde G'_B\to{}^L\widetilde G'_C$, which agree on $\widehat G'$.
  Take $\widetilde\xi'_C=\mathrm{std}_A\circ\widetilde\xi'_A$. Since $\widetilde\xi'_A$ and
  $\widetilde\xi'_B$ extend the embeddings of $\widehat G'$ dual to the projections to $G'$,
  the maps $\widetilde\xi'_C$ and $\mathrm{std}_B\circ\widetilde\xi'_B$ are homomorphisms over
  $W$ that agree on $\widehat G'$. Conjugation by elements of $\mathcal G'$ preserves
  $\widehat G'$, so their ratio $c(x)$ centralizes $\widehat G'$. A connected reductive group is
  the product of its derived group and the identity component of its centre, and the derived
  group of $\widehat{\widetilde G}{}'_C$ lies in $\widehat G'$. So $c(x)$ is central. This gives
  morphisms
  $C\to A$ with $c=1$ and $C\to B$ with a central $c$. Since morphisms do not compare
  characters, the statement places no condition on the character of $C$.
* `ExistenceStatement`: every realization admits auxiliary data. Let $V$ be a finite set of
  places such that the datum is unramified outside $V$ (`Setting.IsUnramifiedOutside`) and
  the local groups $G'_v$ are unramified at the finite places outside $V$. Then the auxiliary
  data can be chosen unramified outside $V$ (`Realization.QuasiSplitAuxiliary.IsUnramifiedOutside`).
  This is Langlands–Shelstad §4.4 and its global analogue in §6.2, as used by Arthur on p. 58.

This module does not compare the transfers attached to different auxiliary data.
