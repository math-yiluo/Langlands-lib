# The principal elliptic triple and its regular classes

Let $F$ be a number field, $G$ a quasi-split connected reductive group
over $F$ and $M$ a dual model of $G$ in a matrix $L$-group ${}^LG$
(`DualModel F G L` in [`DualModel`](../DualModel.md)). Among the endoscopic
data of $G$ in the sense of Kottwitz, *Stable trace formula: cuspidal
tempered terms* (1984), §7.1, the datum $({}^LG,1)$, called *principal*
here, has semisimple element $s=1$ and endoscopic group $G$ itself. This
module builds the corresponding general elliptic triple
(`GaloisEllipticTriple`, see [GaloisTriple](../GaloisTriple.md)). It shows
that every strongly regular class of a triple isomorphic to it has
strongly regular image in $G$ in the sense of the general transfer
predicates of [`GaloisTransfer.RegularTransfer`](RegularTransfer.md).

## The datum and the triple

The principal datum has a homomorphic section, so it is built first as a
split triple (`EllipticTriple`, see [EllipticTriple](../EllipticTriple.md)) and
then mapped to a general triple by `EllipticTriple.toGalois`.

* `principalDatum M` is the endoscopic datum of the untwisted matrix group
  with group $\mathcal H={}^LG$ (closed since it is the whole group),
  $s=1$ (semisimple since its matrix is the identity), the trivial
  cocycle and trivial central coboundary. The condition that
  $\widehat H$ be the identity component of the centralizer of $s$ in
  $\widehat G$ holds because the centralizer of $1$ is $\widehat G$, which
  is connected. The splitting of $\mathcal H\to\operatorname{Gal}(\overline
  F/F)$ comes from the continuous section supplied by `M.section_exists`.
  `principalDatum_group` and `principalDatum_s` record the group and $s$.
* `principalDatum_isElliptic`: an element of $\widehat G$ commuting with
  all of ${}^LG$ commutes with the image of $\widehat G$, so it is
  central.
* `isLocallyTrivialAt_one`: the trivial central cocycle is locally
  trivial for every decomposition homomorphism.
* `splitPrincipalTriple M hG` is the split elliptic triple with $a=1$,
  this datum, endoscopic group $H=G$ and model $M$. Here `hG` is the
  quasi-splitness of $G$.
* `principalTriple M hG` is its image under `EllipticTriple.toGalois`. Its
  extension and its L-group `galoisGroup` are both ${}^LG$, its group is
  $G$ and its model is $M$.

## Self-realization

`GaloisEllipticTriple.realizes_refl` shows that every general elliptic
triple realizes itself through the identity isomorphism with dual
element $1$. For each choice $b$ take $c=b$, the identity of its torus
and $y=1$. The remaining identity is `dualPullback_id` of
[`RegularTransferUnique`](../RegularTransferUnique.md): pullback along the
identity of a geometric torus is the identity on dual points. Hence
`GaloisEllipticTriple.equivalent_refl`: every general elliptic triple is
equivalent to itself.

## Strongly regular images and classes

* `StrongRepresentative.isRepresentedBy_baseChange`: the centralizer of a
  strongly regular representative stays represented by its torus after
  base change to $\overline F$ (`IsRepresentedBy.baseChange` and
  `pointCentralizer_baseChange`, with naturality of
  `baseChangeSectionHom`).
* `admissibleVia_principal`: for the principal triple the identity of a
  torus is admissible with dual element $1$.
* `hasStrongImage_principal`: every strongly regular representative of $G$
  has strongly regular image for the principal triple, through its own
  choice, the identity of its torus and $x=1$.
* `principalClass M hG c` is the strongly regular elliptic class `c`
  viewed as an endoscopic class of the principal triple.
  `comesFrom_principal` shows that it comes from the regular pair
  $(c,1)$, with the identity of the torus, $x=1$ and $u=1$. The last
  condition holds because `toScDual` is a homomorphism.

## Triples isomorphic to the principal triple

`hasStrongImage_of_realizes M hG B e x h r` takes a general elliptic
triple $B$, an isomorphism $e\colon G\xrightarrow{\sim}B.H$, a dual
element $x$ with which the principal triple realizes $B$ through $e$
(`h`), and *any* strongly regular representative $r$ of $B.H$. It proves
that $r$ has strongly regular image in $G$, so the choice of
representative of a class of $B$ does not matter.

The proof runs as follows.

1. Choose any choice $a_0$ for $G$ (`nonempty_choice`) and let $a$ be
   $a_0$ with the maximal torus of $r$, included by $e^{-1}\circ i_r$
   (`Choice.withTorus`, maximal by `IsMaximalTorus.comp_iso`).
2. The realization `h` applied to $a$ gives a choice $c$ of $B.H$, an
   isomorphism $f$ from the torus of $a$ (that is, of $r$) to the torus of
   $c$ with $e\circ i_a=i_c\circ f$, and $y\in\widehat H$ with
   $y\,(x\,\mathrm{emb}_M(a,\cdot)\,x^{-1})\,y^{-1}=\mathrm{emb}_B(c,\cdot)$
   after pullback along $f$. Since $e\circ i_a=i_r$, the inclusion of $r$
   factors as $f$ followed by the inclusion of $c$.
3. That factorization is a conjugation comparison of $r$'s choice and $c$
   over $\overline F$ with conjugator $1$ (`innerIso_one_hom`). The
   comparison theorem `DualModel.compare` of the model of $B$, whose
   L-group is `B.galoisL`, turns it into an element $w$ of the dual group
   of `B.galoisL` with
   $w\,\mathrm{emb}_B(c,\cdot)\,w^{-1}=\mathrm{emb}_B(r,\cdot)$ after
   pullback along $f$. By `B.dual_eq` this dual group is $\widehat H$.
4. The witness of `HasStrongImage` is the choice $a$, the identity of the
   torus and the dual element $(wyx)^{-1}$, which lies in $\widehat G$
   because $\widehat H\le\widehat G$. Admissibility combines steps 2 and
   3, with `dualPullback_comp` and `dualPullback_id` cancelling $f$
   against $f^{-1}$.
5. The centralizer condition is `isRepresentedBy_baseChange` for $r$,
   carried to $G_{\overline F}$ by the base change of $e^{-1}$
   (`isRepresentedBy_pointCentralizer_comp_iso` and
   `rationalPoints_map_comp_iso` from
   [`RepresentativeTransport`](../RepresentativeTransport.md)).
