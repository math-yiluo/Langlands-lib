# Proof of the descent of the torus quotient in an unramified diagram

This module proves `DiagramQuotientDescentStatement` from
`Langlands.Endoscopy.Weighted.DiagramQuotientDescent` as the theorem
`diagramQuotientDescent`. The statement is the rationality of the map (2) on
p. 70 of the 15 May 2006 manuscript of Waldspurger's *L’endoscopie tordue
n’est pas si tordue* (proof of §5.9(ii); condition (5) on p. 26), as used in
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152; notation and
conventions are those of the paired statement page. The proof below is the one
implemented in Lean.

Throughout, $K=F^{\rm sep}$ (`SeparableClosure F`), $\Gamma=\mathrm{Gal}(K/F)$
acts on the $K$-points of every $F$-group scheme by
`GaloisPoint.conjugate` (written $\rho\cdot x$), $\sigma$ is
`diagramFrobenius F` and $I$ is `separableInertia F`. For a homomorphism
$f:G_K\to H_K$ of base-changed groups, $P(f):G(K)\to H(K)$ is
`diagramExtensionPoints f`.

## Outline

1. Put $\pi_0=d^{-1}\circ\xi\circ c:S_K\to B_K$. On $K$-points,
   $P(\pi_0)=d^{-1}\circ q\circ c$, where $c$ and $d$ also denote the induced
   isomorphisms $S(K)\cong T(K)$, $B(K)\cong U(K)$.
2. $P(\pi_0)$ commutes with $\sigma$ (from the Frobenius hypothesis) and with
   every element of $I$ (from the inertia hypothesis).
3. Every point of $S(K)$ and of $B(K)$ is fixed by the fixing subgroup of some
   finite subextension. Since $\Gamma$ is generated, up to such fixing
   subgroups, by $\sigma$ and $I$, the map $P(\pi_0)$ commutes with all of
   $\Gamma$.
4. A Galois-equivariant homomorphism between smooth affine groups over $K$
   descends: there is $\pi:S\to B$ with $\pi_K=\pi_0$.
5. On $K$-points, $\pi$ is $d^{-1}\circ q\circ c$, and $c$ intertwines $\beta$
   with $\alpha$. So the quotient description of $q$ (`IsDiagramQuotient` for
   $\alpha$) becomes the quotient description of $\pi$ for $\beta$.

## Section `Generic`: descent of equivariant homomorphisms

- `basePoints_comp`: on $K$-points, composing a rational point of $G_K$ with
  $f$ is `diagramExtensionPoints f`, read through
  `TransferFactor.basePoints`.
- `exists_descentBasePoint_eq`, `descentBasePoint_comp`: every rational point of
  $G_K$ is the descent transport (`descentBasePoint`) of a rational point, and a
  homomorphism $f$ whose action on $K$-points commutes with $\rho$ commutes with
  descent transport along $\rho$.
- `descentBasePoint_comp_conj`, `compat_of_hom_hom`, `point_comp_conj_eq`,
  `compat_of_dense`: these lemmas are stated for an arbitrary base morphism
  $b:S\to B$ and an endomorphism $a$ of $S$ over $B$. If descent transport is
  surjective on rational points and commutes with $f$, then the canonical
  descent comparison of $f$ agrees with $f$ on rational points. When the
  source has dense rational points, is reduced and the target is separated,
  $f$ is compatible with the descent isomorphisms (`descentBaseChangeIso`).
  Density is `hom_ext_of_denseRationalPoints`.
- `smooth_baseChange`, `isReduced_baseChange`, `isSeparated_baseChange`:
  stability of these properties under base change to $K$.
- `compat_of_points`: over a separably closed $K$, the source has dense rational
  points (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), so the previous
  lemma applies to $b$ = `algebraBaseMap F K` and $a$ = `galoisBaseMap F K ρ`.
- `exists_hom_of_equivariant`: if $K/F$ is a separable closure, $G,H$ are
  affine, $G$ is smooth and $P(f)$ commutes with every $\rho\in\Gamma$, then
  $f=f_{0,K}$ for some $f_0:G\to H$. This is `Descent.GaloisHom.exists_hom`
  applied with the compatibilities of `compat_of_points`.

## Section `Abstract`: the two group-theoretic steps

These are statements about groups $X_S,X_T,X_B,X_U,X_G,X_H$ with a
multiplicative action of a group $\Gamma$. The maps
$s_K,t_K,b_K,u_K$ embed $X_S,X_T$ in $X_G$ and $X_B,X_U$ in $X_H$. The maps
$c:X_S\to X_T$ and $d:X_B\cong X_U$ satisfy $t_K(c(a))=g\,s_K(a)\,g^{-1}$ and
$u_K(d(x))=h\,b_K(x)\,h^{-1}$, and $q:X_T\to X_U$ is a homomorphism.

- `smul_conj`: $\rho(gxg^{-1})=\rho(g)\rho(x)\rho(g)^{-1}$.
- `frobenius_step`: suppose $s_K,t_K,b_K$ commute with $\sigma$, $b_K$ is
  injective, and the Frobenius hypothesis of the statement holds: for all $x,y$,
  $t_K(y)=\operatorname{Int}(g\sigma(g)^{-1})(t_K(\sigma x))$ implies
  $\sigma(u_K(q(x)))=\operatorname{Int}(\sigma(h)h^{-1})(u_K(q(y)))$. Then
  $d^{-1}qc(\sigma a)=\sigma(d^{-1}qc(a))$. Apply the hypothesis to
  $x=c(a)$, $y=c(\sigma a)$; the premise is the conjugation identity for $c$.
  Writing $q(c(\cdot))=d(d^{-1}q(c(\cdot)))$ and expanding with the identity for
  $d$, both sides become conjugates by $\sigma(h)$. Cancelling them and using
  injectivity of $b_K$ gives the claim.
- `inertia_step`: if $\tau$ fixes $g$ and $h$, all four embeddings commute with
  $\tau$, $t_K,u_K$ are injective and $q$ commutes with $\tau$, then so does
  $d^{-1}qc$. The conjugation identities and injectivity show that $c$ and $d$
  commute with $\tau$.

## Section `Closure`: generation by Frobenius and inertia

- `exists_frobenius_inertia_mul`: let $L$ be a finite subextension of $K/F$
  and $\tau\in\Gamma$. Then $\tau=\sigma^m\varepsilon\nu$ with $m\in\mathbb Z$,
  $\varepsilon\in I$ and $\nu$ fixing $L$. By
  `UnramifiedUnitLangProof.exists_zpow_eq_on`, some power $\sigma^m$ agrees with
  $\tau$ on the finite extension $L\cap K^{I}$ (here $K^I$ is
  `inertiaFixedField F`). Let $H=\mathrm{Fix}(L)\cdot I$, an open, hence closed,
  subgroup. Its fixed field lies in $L\cap K^I$, so infinite Galois theory
  (`InfiniteGalois.fixingSubgroup_fixedField`) puts $\tau^{-1}\sigma^m$ in $H$.
  Since $I$ is normal, $H=\mathrm{Fix}(L)\,I$ as a set (`Subgroup.mul_normal`).
- `equivariant_of_frobenius_inertia`: take a map $p:X\to Y$ of $\Gamma$-sets
  that commutes with $\sigma$ and with every element of $I$, such that each $a$
  and $p(a)$ are fixed by the fixing subgroup of some finite subextension. Then
  $p$ commutes with all of $\Gamma$. The elements commuting with $p$ form a
  subgroup containing $\sigma^m\varepsilon$, and $\nu$ acts trivially on both
  $a$ and $p(a)$.

## Section `Points`: point maps

- `diagramExtensionPoints_apply`, `diagramExtensionPoints_comp`,
  `diagramExtensionPoints_id`: $P(f)(x)$ is `basePoints` of the composite of the
  rational point attached to $x$ with $f$. Hence $P$ is functorial.
- `affinePointsTarget_eq_diagramExtensionPoints`: for $f:G\to H$ over $F$,
  $P(f_K)$ is `affinePointsTarget G f` (`TransferFactor.basePoints_comp_baseChange`).
- `diagramExtensionPoints_inv_hom`, `pointsEquiv`: an isomorphism of
  base-changed tori induces an isomorphism of $K$-points.
- `baseChangeCoeffEquiv_symm_eq_sectionOver`, `basePoints_symm_eq_sectionOver`:
  the rational point of $G_K$ attached to $g\in G(K)$ is
  `GeometricLie.sectionOver K g`.
- `conjugatesTori_points`: if `GeometricLie.ConjugatesTori K s t g c`, then
  $t_K(c(a))=g\,s_K(a)\,g^{-1}$ on $K$-points. This comes from
  `TransferFactor.basePoints_comp_baseChange_innerIso`.
- `affinePointsTarget_smul`, `affinePointsTarget_injective`,
  `affinePointsTarget_comp`: homomorphisms commute with the Galois action on
  $K$-points, a closed subgroup (in particular a maximal torus) is injective on
  $K$-points, and composition acts by composition.

## Section `Quotient`

- `isQuotient_transport`: let $c:X_S\cong X_T$, $d:X_B\cong X_U$ and
  $c\circ\beta_K=\alpha_K\circ c$. If $q$ is onto with kernel
  $\{y\,\alpha_K(y)^{-1}\}$, then $p=d^{-1}\circ q\circ c$ is onto with kernel
  $\{y\,\beta_K(y)^{-1}\}$.

## The theorem

In `diagramQuotientDescent`, the tori $S$ and $B$ are affine
(`SplittingAssembly.isAffine_of_isTorus`) and smooth (`IsTorus.smooth`). The
identity $P(\pi_0)=d^{-1}\circ q\circ c$ is two applications of
`diagramExtensionPoints_comp`. Equivariance under $\sigma$ and under $I$ is
`frobenius_step` and `inertia_step`. Their inputs are `affinePointsTarget_smul`,
`affinePointsTarget_injective` (with the closed-subgroup part of
`IsMaximalTorus`), `conjugatesTori_points`, and the hypotheses of the
statement. The finite fields of definition come from
`LeviCoverIndexProof.exists_finite_fixing`, applied to $a$ in $S$ and to
$P(\pi_0)(a)$ in $B$ and joined by $E_1\sqcup E_2$. Then
`equivariant_of_frobenius_inertia` and `exists_hom_of_equivariant` give $\pi$
with $\pi_K=\pi_0$.

For the quotient description, `affinePointsTarget_eq_diagramExtensionPoints`
gives $\pi=d^{-1}\circ q\circ c$ on $K$-points. The identity
$c(\beta(y))=\alpha(c(y))$ is checked after the injective map $t_K$. Both
sides become $g\,\theta(s_K(y))\,g^{-1}$, using $s\theta=\beta s$,
$t\theta=\alpha t$, `conjugatesTori_points` and $\theta(g)=g$. Then
`isQuotient_transport` concludes.
