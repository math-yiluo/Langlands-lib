# The identity triple of SL₂ and the transfer of the unit

Let $F$ be a number field, $G=\mathrm{SL}_2$ over $F$ (`group F`), $M$ a
dual model of $G$ and $B$ a general elliptic triple (`GaloisEllipticTriple`,
see [GaloisTriple](../../GaloisTriple.md)) that the principal triple of
[`PrincipalTriple`](../PrincipalTriple.md) realizes through an isomorphism
$\varphi\colon G\xrightarrow{\sim}B.H$ and a dual element $x$. Given a trace
index `I` and a bijection $e$ of elliptic traces with strongly regular
elliptic classes of $G$ compatible with `I.cl`, the definition
`neutralTransfer` builds the structure `NeutralTransfer e M B` of
[`GaloisTransfer.SL2.Transfer`](Transfer.md): the endoscopic classes of $B$ are in bijection
with the elliptic traces, the class over a trace $t$ is the image under
$\varphi$ of the class $e(t)$, and it comes exactly from the regular pair
$(e(t),1)$, that is, from the class $e(t)$ with the unit of its Kottwitz
group.

The results assumed are passed as hypotheses: `SL2.StrongIndexStatement`
([`StrongIndex`](../../SL2/StrongIndex.md)) and the general statements
`GaloisTransfer.RegularTransferStatement`
([`RegularTransfer`](../RegularTransfer.md)) and
`GaloisTransfer.EndoscopicPairCorrespondenceStatement`
([`EndoscopicPairCorrespondence`](../EndoscopicPairCorrespondence.md)).
This file does not prove them.

## Choices for groups isomorphic to SL₂

* `coverChoice φ hH T i hi` is the choice for a connected reductive group
  $H$ isomorphic to $G$ by $\varphi$ with maximal torus `i : T ⟶ H`, derived
  subgroup and simply connected cover both $G$, derived inclusion
  $\varphi$ and covering map the identity. The cover property is
  `SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) F` from
  [`SplitK2CoverRankOne`](../../../../Covering/BrylinskiDeligne/SplitK2CoverRankOne.md),
  with the derived-subgroup clause carried along $\varphi$
  (`comp_iso_via_comap`).
* `isIso_scToTorus_coverChoice`: for these choices the projection from the
  preimage torus is an isomorphism, by `isIso_scToTorus_of_isIso` of
  [`RepresentativeTransport`](../../RepresentativeTransport.md), since the
  covering map composed with the derived inclusion is $\varphi$.

## Elliptic tori and Kottwitz groups

* `StrongClass.rep_stable`: the chosen representative of a strong class
  lies in that class.
* `exists_tr`: every elliptic trace is the trace of a torus point, since
  the fibre of `I.tr` over it has cardinality $2$ (`I.card`).
* `isEllipticTorus_of_stable`: let $r$ be a strongly regular
  representative of $G$ whose geometric class is `I.cl t` for some trace
  $t$. By `exists_tr` the class is the class of a regular point $z$ of the
  norm-one torus of a quadratic extension $E$, so the third clause of
  `StrongIndexStatement` gives an isomorphism from the torus of $r$ to the
  norm-one torus of $E$. Any choice $a$ for any group, with torus
  isomorphic to that of $r$ and with `IsIso a.scToTorus`, is then elliptic
  by the first clause of `normOne_kottwitzGroup`
  ([`DualProof`](../../SL2/DualProof.md)).
* `exists_kottwitz_ne_one`: in the same situation the Kottwitz group of
  $r$ has order $2$ by `StrongIndexStatement`, hence a nontrivial element.
* `simplyConnected_of_strongIndex`: the derived subgroup of every choice of
  $G$ is simply connected (second clause of `StrongIndexStatement`).

## Transported classes

* `transportRep` carries a representative $r$ of $G$ as above to $H$ by
  `StrongRepresentative.transport`, with the cover data of `coverChoice`;
  its ellipticity is `isEllipticTorus_of_stable` with the identity of the
  torus. `transportRep_element` and `transportRep_stable` give its element
  $\varphi(r)$ and its geometric class.
* `neutralClass hS I M hR s hs` is the geometric class of the transport of
  `s.rep` to $B.H$. It is an endoscopic class of $B$ by
  `hasStrongImage_of_realizes`, which applies to every strongly regular
  representative of $B.H$, so the representative chosen for the new class
  does not matter. `neutralClass_geometric` writes its geometric class as
  `classVia φ s.rep.element` and `neutralClass_map` as the image of the
  class of $s$ under `GeometricClass.map φ.hom`.

## The pairs

* `comesFrom_neutralClass`: the class `neutralClass … s` comes from the
  pair $(s,1)$. By `comesFrom_principal` the class $s$ of the principal
  triple comes from $(s,1)$. The first clause of
  `EndoscopicPairCorrespondenceStatement` turns this into the statement
  for $B$, given an isomorphism of triples (here $\varphi$ with $x$) that
  carries the principal class to the new class; the carrying condition is
  `neutralClass_geometric`.
* `eq_of_comesFrom_neutralClass`: by the uniqueness clause of
  `RegularTransferStatement`, $(s,1)$ is the only pair from which the class
  comes.

## The bijection

* `neutral_injective`: if two traces $t,t'$ give the same class, that
  class comes from $(e(t'),1)$ and only from $(e(t),1)$, so $e(t)=e(t')$
  and $t=t'$.
* `neutral_surjective`: let $w$ be an endoscopic class of $B$.
  `RegularTransferStatement` gives a pair $(s,\kappa)$ from which $w$
  comes, with an $F$-isomorphism $f$ from the torus of the representative
  of $w$ to the torus of `s.rep`. Transport the representative of $w$ back
  to $G$ along $\varphi^{-1}$, with the cover data of an arbitrary choice
  $c_0$ of $G$; that choice is elliptic by `isEllipticTorus_of_stable`
  applied to `s.rep` and $f$, the projection being an isomorphism by the
  second clause of `StrongIndexStatement`. Its class $s_0$ satisfies
  $\varphi(s_0)=w$ by `stable_transport` and `GeometricClass.map_iso_symm`,
  so $w$ is the class over the trace $e^{-1}(s_0)$.
* `neutralTransfer` assembles these: the isomorphism is $\varphi$, the
  bijection is `Equiv.ofBijective` of the two lemmas, `point` is
  `neutralClass_geometric`, and `pair` is `eq_of_comesFrom_neutralClass`
  in one direction and `comesFrom_neutralClass` in the other.
