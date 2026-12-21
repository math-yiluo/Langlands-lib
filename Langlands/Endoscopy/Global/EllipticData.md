# Relevance, ramification and the sets of global endoscopic data

This module forms the indexing sets $\mathcal E(G)$, $\mathcal E_{\rm ell}(G)$,
$\mathcal E(G,V)$ and $\mathcal E_{\rm ell}(G,V)$ of Arthur, *A stable trace
formula I* (J. Inst. Math. Jussieu 1, 2002), §4, pp. 57–58, for a setting `S : Setting F`
(`Langlands.Endoscopy.Global.Setting`), and proves that their defining conditions
are invariant under equivalence of data.

## Ramification

`inertia v` is the inertia subgroup of $\mathrm{Gal}(\bar F_v/F_v)$ at a finite
place $v$ (`Langlands.LocalGalois.absoluteInertia` of the completion, with its
valuative relation `FiniteCompletion.valuativeRel`). `S.weilInertia v` is its
inverse image in the local Weil-type group $W_v$.

`IsUnramifiedGroup v H` says that a group $H$ over $F_v$ is quasi-split and split
over the maximal unramified extension (`Stabilization.Conventions.groupUnramified`).
`S.ramified` is $V_{\rm ram}(G)$: the archimedean places together with the
finite places at which some component of the local K-group $G_v$ is not
unramified. Arthur (p. 54) notes $V_{\rm ram}(G)=V_{\rm ram}(G_\alpha)$ for every
component $G_\alpha$. `S.IsAdmissible V` says that the finite set $V$ contains
$V_{\rm ram}(G)$; `IsAdmissible.infinite_mem` and `IsAdmissible.mono` are
immediate.

The unramified condition is imposed on the datum itself. `S.IsUnramifiedAt D v`
says that every $w$ in the inertia subgroup of $W_v$ has a lift $(g,w)$ in
$\mathcal G'$, over the localization of $w$, that centralizes $\widehat G'$.
The elements of $\mathcal G'$ over a given $w$ form a coset of $\widehat G'$, so
this says that inertia at $v$ acts on $\widehat G'$ through $\mathcal G'$ by inner
automorphisms. Equivalently, the Galois action on the based root datum of $G'$
is trivial on inertia, so $G'$ is unramified at $v$ (it is quasi-split), the
meaning of "unramified outside $V$" on p. 58. `S.IsUnramifiedOutside D V` asks
this at every finite place outside $V$; it is monotone in $V$.

`cocycle_locallyTrivial` restates the requirement built into
`GlobalStandardEndoscopicDatum`: the global central cocycle of a datum becomes a
coboundary after localization at every place (Kottwitz–Shelstad, *Foundations of
twisted endoscopy*, (2.1.4a), for the trivial class).

## Relevance

`S.setoid` is the equivalence of global data
(`GlobalEndoscopicDatum.equivalenceSetoid`: conjugation by an element of
$\widehat G$ carrying $\mathcal G'_1$ to $\mathcal G'_2$ and $s'_1$ into
$Z(\widehat G)s'_2$).

`S.IsRelevant D` says that `D` is equivalent to a datum having a realization
(`Realization`) that is relevant at every place (`Realization.IsRelevant` of
`Langlands.Endoscopy.Global.Image`). Relevance is a property of the equivalence
class, as in Arthur, pp. 57–58. `RealizationTransportStatement S` is the statement
that a realization of `D` yields a realization of any equivalent datum by the
same group, relevant if the given one is (conjugating the Galois form and the
dual embeddings by the element of the equivalence). Under it, `isRelevant_iff`
proves that `D` is relevant if and only if `D` itself has a relevant
realization. This file states the transport and does not prove it.

## The indexing sets

For a condition `P` on data, `S.ClassesWith P` is the quotient of the data
satisfying `P` by equivalence. Then:

| Lean | Arthur | condition on a representative |
|---|---|---|
| `S.E` | $\mathcal E(G)$ | relevant |
| `S.Eell` | $\mathcal E_{\rm ell}(G)$ | relevant, elliptic |
| `S.EOutside V` | $\mathcal E(G,V)$ | relevant, unramified outside $V$ |
| `S.EellOutside V` | $\mathcal E_{\rm ell}(G,V)$ | relevant, elliptic, unramified outside $V$ |

Ellipticity is `EndoscopicDatum.IsElliptic` of the underlying datum: the identity
component of the elements of $\widehat G'$ centralizing $\mathcal G'$ lies in
$Z(\widehat G)$. Arthur takes $V\supseteq V_{\rm ram}(G)$; the sets are defined for
every finite $V$, and `IsAdmissible` records the hypothesis where it is used.

`ClassesWith.map` sends classes along an implication of conditions;
`ClassesWith.map_injective` proves it injective, since both quotients are taken
by the same relation. This gives the inclusions `Eell.toE`,
`EellOutside.toEell`, `EellOutside.toEOutside`, `EOutside.toE`, and the maps for
enlarging the finite set, `EOutside.enlarge` and `EellOutside.enlarge` for
$V\subseteq V'$, with `EellOutside.enlarge_refl`, `EellOutside.enlarge_trans`,
`EellOutside.toEell_enlarge` and the injectivity statements.

## Invariance

Let $x$ be an equivalence from `D` to `E`. Then:

* `mem_group_of_isEquivalence` and `conj_mem_dual_of_isEquivalence`: conjugation
  by $(x,1)$ carries $\mathcal G'_D$ into $\mathcal G'_E$ and $\widehat G'_D$
  into $\widehat G'_E$;
* `IsUnramifiedAt.of_isEquivalence`: if $(g,w)\in\mathcal G'_D$ centralizes
  $\widehat G'_D$, then $(xgx^{-1},w)\in\mathcal G'_E$ centralizes
  $\widehat G'_E$; with `IsEquivalence.isUnramifiedAt_iff` and
  `IsUnramifiedOutside.of_isEquivalence`;
* `isElliptic_of_isEquivalence`: conjugation by $x^{-1}$ is a homeomorphism of
  $\mathrm{GL}_n(\mathbb C)$ carrying the centralizer set of `E` into that of
  `D` and $1$ to $1$, hence the identity component of the first into that of
  the second, which lies in $Z(\widehat G)$; central elements are fixed by
  conjugation by $x\in\widehat G$. With `IsEquivalence.isElliptic_iff`;
* `IsRelevant.of_equivalent` follows from transitivity of the relation, and
  `IsEllipticOutside.of_equivalent` combines the three.

## Localization and the ordinary group case

`Realization.localize_dual`: the localization of a realized datum at $v$
(`GlobalEndoscopicDatum.localize`) has the dual group $\widehat G'$ of the
realizing group.

`IsOrdinary.subsingleton_localIndex`: if the K-group has one component, so does
every localization $G_v$. The map from global components to families of local
components (`GlobalKGroup.components`) is bijective; two local components at
$v$, completed by the localizations of a fixed global component elsewhere,
have preimages that coincide, so the components agree. Thus in the ordinary
group case the local images of `Langlands.Endoscopy.Global.Image` are taken in
$G_v(F_v)$ itself, and relevance is that of Langlands–Shelstad for the
connected group $G$.
