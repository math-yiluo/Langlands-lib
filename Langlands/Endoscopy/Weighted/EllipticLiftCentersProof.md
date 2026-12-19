# Ellipticity and connected fixed centres in a family of lifts: proof

`Langlands.Endoscopy.Weighted.ellipticLiftCenters` proves
[`EllipticLiftCentersStatement`](EllipticLiftCenters.md) for every based datum $D$ and every
group $\Gamma$. The statement isolates consequences of the Levi ellipticity assumption in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 161–162, 165–166
and 168 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

The argument is a deduction from three statements of the Library, and it is recorded as
`ellipticLiftCenters_of`, which assumes

* `InducedCenterIntersectionsStatement D Γ` (restriction of centrality and the three
  intersections of p. 168),
* `LeviCenterProductStatement D` (character equations, inclusion and $R=S\,R^0$ for a
  standard Levi pair of fixed centres),
* `RealDualTorusStatement D D` (real directions of subgroups of the dual torus).

`ellipticLiftCenters` applies it to `inducedCenterIntersections`, `leviCenterProduct` and
`realDualTorus`.

Throughout, for a subgroup $S$ of the dual torus write $\mathfrak a(S)$ for
`torusDirections D S` and $S^0$ for `dualNeutral D S`. A *torus kernel* is a subgroup cut out by
integral character equations (`IsTorusKernel`). Write $[L:L\cap K]$ for `K.relIndex L`,
which is zero when the index is infinite.

## General lemmas

* `torusDirections_mono`: if $R\le S$ then $\mathfrak a(R)\le\mathfrak a(S)$, since every
  character trivial on $S$ is trivial on $R$.
* `dualNeutral_le` (from `InducedCenterIntersectionsProof`): $S^0\le S$.
* `dualNeutral_mono`: if $S\le S'$ then $S^0\le S'^0$. Both identity components are taken for
  the topology induced by evaluation at the characters. The inclusion $S\to S'$ is continuous
  for these topologies, so it maps the identity component of $S$ into that of $S'$.

Under `RealDualTorusStatement D D`:

* `le_torusDirections_realSubtorus`: every real subspace $U$ is contained in the directions of
  `realSubtorus D U`. A character $y$ trivial on this subtorus lies in the vanishing lattice of
  its directions, which is the saturation of the vanishing lattice of $U$ by the third clause.
  Hence $n y$ is killed by $U$ for some $n>0$, and so is $y$ over $\mathbb R$.
* For a torus kernel $S$ the fourth clause gives $S^0=$ `realSubtorus D` $\mathfrak a(S)$.
  Hence $S^0$ is a torus kernel (`isTorusKernel_dualNeutral`), and
  $\mathfrak a(S^0)=\mathfrak a(S)$ (`torusDirections_dualNeutral`): the inclusion $\le$ is
  monotonicity and $\ge$ is the previous lemma. The finite index test of the fourth clause then
  gives $[S:S\cap S^0]\ne0$ (`relIndex_dualNeutral_ne_zero`).

The private lemma `relIndex_ne_zero_of_le` says that if $H\cap L\le K$ and $[L:L\cap H]$ is
finite then so is $[L:L\cap K]$.

## Placed dual groups

* `PlacedDual.liesIn_of_isInduced` (from `InducedCenterIntersectionsProof`): the centralizer
  description `IsInduced` supplies `LiesIn`.
* `PlacedDual.fixed_le_of_torus_eq_top`: if $B$ lies in $A$, the actions agree on the centre of
  $A$ and the torus of $B$ is the whole coordinate torus, then the first clause of
  `InducedCenterIntersectionsStatement` reads $Z_A\cap Z_B^\Gamma=Z_A^\Gamma$, so
  $Z_A^\Gamma\le Z_B^\Gamma$.
* `PlacedDual.fixed_le_of_fullRankIn` is the first conjunct of the statement. The fixed centre
  of $A$ lies in the image of the torus of $A$, which equals the torus of $B$, so
  $Z_A^\Gamma=Z_A^\Gamma\cap T_B=Z_A\cap Z_B^\Gamma\le Z_B^\Gamma$.

## The family of lifts

Fix `X : EndoscopicLifts (DualTorus D)`, a `PlacedInduction` $P$ and `X.StandardLevis`.
`LeviCenterProductStatement` applied to the two standard Levi pairs shows that
`fixedM`, `fixedG`, `M'` and every `induced q` are torus kernels, that `induced q ≤ M'`, and
that `M' = induced q ⊔ M'^0`. For `M'` the pair at the base lift `X.toLiftCoset.base` is used.

### Twisted branch

Put $T=(\widehat T^{\widehat\theta})^0$ = `dualNeutral D (twistFixed D P.θ)`. The second part of
`InducedCenterIntersectionsStatement` gives
$M\cap M'=F_M\cap T$, $G\cap M'=F_G\cap T$ and $G\cap Q_q=G\cap M'$, writing $F_M,F_G$ for
`fixedM`, `fixedG` and $Q_q$ for `induced q`. Since `fixM` and `fixG` place $F_M$ and $F_G$ inside
`twistFixed D P.θ`, `dualNeutral_mono` gives $F_M^0,F_G^0\le T$.

* $F_M^0\le F_M\cap T=M\cap M'\le M'$, hence
  $\mathfrak a(F_M)=\mathfrak a(F_M^0)\le\mathfrak a(M')$.
* `levi_elliptic` says $[M':M'\cap M]$ is finite. As $M\cap M'=F_M\cap T\le F_M$, also
  $[M':M'\cap F_M]$ is finite, and the index test gives $\mathfrak a(M')\le\mathfrak a(F_M)$.
  So the directions agree, and both identity components equal the real subtorus of these
  directions. The index $[M':M'\cap M'^0]$ is finite by `relIndex_dualNeutral_ne_zero`.
* For a lift $q$, $F_G^0\le F_G\cap T=G\cap M'=G\cap Q_q\le Q_q$, so
  $\mathfrak a(F_G)\le\mathfrak a(Q_q)$.
* If $[Q_q:Q_q\cap G]$ is finite, then $G\cap Q_q=F_G\cap T\le F_G$ makes
  $[Q_q:Q_q\cap F_G]$ finite, so $\mathfrak a(Q_q)\le\mathfrak a(F_G)$ and the directions agree.
  Conversely, if they agree then $\mathfrak a(Q_q)\le\mathfrak a(F_G^0)$, so
  $[Q_q:Q_q\cap F_G^0]$ is finite by the index test. Since $F_G^0\le F_G\le G$ (`fixedG_le`),
  $[Q_q:Q_q\cap G]$ is finite.

### Ordinary branch

Here $G=F_G$ and $M=F_M$. The initial centralizer description gives $\widehat{M'}$ inside
$\widehat M$, and the induced descriptions, at a representative $s z$ of $q$, give
$\widehat{G[s']}$ inside $\widehat G$. All tori are full and the actions agree on the
original centres, so `PlacedDual.fixed_le_of_torus_eq_top` gives
$M=F_M\le Z_{\widehat M}^\Gamma\le M'$ and $G=F_G\le Z_{\widehat G}^\Gamma\le Q_q$.

For the product, $Q_q\le M'$ and $M\le M'$ give $Q_qM\le M'$. Conversely, $M\le M'$ gives
$\mathfrak a(F_M)\le\mathfrak a(M')$, and finiteness of $[M':M'\cap M]$ gives the reverse
inclusion, so $M'^0=F_M^0\le M$. Then $M'=Q_q\,M'^0\le Q_q M$.
