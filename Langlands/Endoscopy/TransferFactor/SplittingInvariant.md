# The splitting invariant λ(T) and the term Δ_I

This module states the splitting invariant $\lambda(T)$ of Langlands–Shelstad,
*On the definition of transfer factors* (Math. Ann. 278, 1987), §2.3, and the term
$\Delta_I=\langle\lambda(T_{\mathrm{sc}}),s_T\rangle$ of LS §3.2, for a quasi-split
group.

Throughout, $F$ is a field, $K$ a separable closure of $F$ (for $\Delta_I$,
`IsSepClosure F K`, and $F$ is a nonarchimedean local field), and
$\Gamma=\operatorname{Aut}(K/F)$ (`K ≃ₐ[F] K`). $G$ is an affine group scheme over
$F$. Its $K$-points are `affinePoints G (CommAlgCat.of F K)`, with the Galois action
`σ • g` and the group cohomology conventions of the module
`Langlands.Endoscopy.TransferFactor.Invariant`.

## The setting of LS §2.3

LS fix an $F$-splitting $(\bar B,\bar T,\{X_\alpha\})$ of a quasi-split $G$, a
maximal $F$-torus $T$ with $a$-data $\{a_\alpha\}$ for the Galois action on its
roots, and $h\in G(K)$ with $(B,T)^h=(\bar B,\bar T)$ for a Borel subgroup
$B\supset T$. So $\operatorname{Int}(h^{-1})$ carries $T$ onto $\bar T$. Let
$\sigma_T$ be the transport of $\sigma\in\Gamma$ from $T$ to $\bar T$ by
$\operatorname{Int}(h^{-1})$. Then $\sigma_T=\omega_T(\sigma)\rtimes\sigma$, where
$\omega_T(\sigma)$ is the Weyl element given by $\operatorname{Int}(h^{-1}\sigma(h))$.
LS set
$$x(\sigma_T)=\prod_{\alpha>0,\ \sigma_T^{-1}\alpha<0}\alpha^\vee(a_\alpha),\qquad
m(\sigma_T)=x(\sigma_T)\,n(\omega_T(\sigma)).$$
Here the product runs over the roots of $\bar T$ positive for $\bar B$, and $n$ is
the Tits section of the splitting (module
`Langlands.Endoscopy.TransferFactor.TitsSection`). Then
$\sigma\mapsto h\,m(\sigma_T)\,\sigma(h)^{-1}$ is a 1-cocycle of $\Gamma$ in $T(K)$,
and $\lambda(T)\in H^1(F,T)$ is its class. LS show that $\lambda(T)$ does not depend
on $h$ or on $B$ (§2.3.3, Lemma 2.3.A), and they record how it changes with the
splitting and the $a$-data (§§2.3.1–2.3.2).

## Definitions

- `basePoints F K G` identifies the $K$-points of the base change $G_K$
  (morphisms `Over.mk (𝟙 (Spec K)) ⟶ G_K.X`, the points used for the Tits section)
  with the $K$-valued points of $G$. It composes the Library's
  `CocharacterSplitting.precompEquiv` along `ringTestSelfIso K` with
  `Lie.affineBaseChangeEquiv`.
- `IsRationalSplitting d` says that the pinning data
  `d : GaloisPinningData F K G` is an $F$-splitting. This data is a torus $\bar T$
  over $F$, split over $K$ and maximal in $G_K$, with a reduced root datum of
  $(G_K,\bar T_K)$, a base and simple root vectors $X_a$. The condition has two
  parts:
  - for every $\sigma$, the Galois action `d.galoisAction σ` on the root datum
    preserves the base, so $\bar B$ is defined over $F$;
  - for every $\sigma$ and every simple root $a$, with $b=\sigma a$ (also simple),
    the root homomorphisms $x_a$, $x_b$ normalized by $X_a$, $X_b$
    (`IsNormalizedRootHom`) satisfy $\sigma(x_a(c))=x_b(\sigma c)$ for all
    $c\in K$.

  The second part replaces $\sigma(X_a)=X_{\sigma a}$. It is stated on points
  because the Library has no Galois action on the Lie algebra of $G_K$. The two
  agree because $\sigma\circ x_a\circ\sigma^{-1}$ is a root homomorphism for
  $\sigma a$ with differential $\sigma(X_a)$.
- `IsConjugatingIso d i h e` says that the isomorphism
  $e\colon\bar T_K\to T_K$ is $\operatorname{Int}(h)$ on $K$-points:
  $i(e(\bar t))=h\,\bar t\,h^{-1}$ in $G(K)$. Here $i\colon T\to G$ is the maximal
  torus. The pair $(h,e)$ expresses $h^{-1}Th=\bar T$ together with the
  isomorphism $\operatorname{Int}(h)$ of the tori.
- `transportedRoot d e j` is the root $\beta_j=\alpha_j\circ e^{-1}$ of $T_K$
  attached to the root $\alpha_j$ of $\bar T_K$. Its coroot is
  $\beta_j^\vee=e\circ\alpha_j^\vee$.
- `splittingTorusPart d aData e σ` is the element
  $$h\,x(\sigma_T)\,h^{-1}=\prod_j\beta_j^\vee(a_{\beta_j})\in T(K)$$
  (a `finprod`). The product runs over the indices $j$ such that $\alpha_j$ is
  positive for the base (`IsPos`) and every $j'$ with
  $\beta_{j'}=\sigma^{-1}\beta_j$ is not positive. The coroot values are computed
  with `WeilGm.cocharacterValue`. This is $x(\sigma_T)$ transported to $T$ by
  $\operatorname{Int}(h)$. Under this transport, $\alpha_j$ goes to $\beta_j$,
  $\alpha_j^\vee(a)$ goes to $\beta_j^\vee(a)$, and $\sigma_T^{-1}\alpha_j$ goes to
  $\sigma^{-1}\beta_j$, where $\sigma$ acts on $X^*(T_K)$ by
  `characterLattice.galoisRepresentation`. The $a$-data are a function on
  $X^*(T_K)$, as in the module `Langlands.Endoscopy.TransferFactor.MaximalTorus`.
  The transported $a$-data on $\bar T$ are $\alpha_j\mapsto a_{\beta_j}$.
- `IsSplittingCocycle d i aData z` says that for some $h\in G(K)$ and
  $e=\operatorname{Int}(h)$ as above, and for each $\sigma$, there are a Weyl
  element $w$, a point $n$ of $G_K$ and $\bar t\in\bar T(K)$ with:
  - `IsTitsElement` for $w$ and $n$, so $n=n(w)$;
  - $h^{-1}\sigma(h)=n\,\bar t$;
  - $z(\sigma)=h\,x(\sigma_T)h^{-1}\cdot h\,n\,\sigma(h)^{-1}$ in $G(K)$, which is
    $h\,m(\sigma_T)\,\sigma(h)^{-1}$.

  The second condition characterizes $w=\omega_T(\sigma)$: the Tits element
  $n(\omega)$ represents $\omega$ in $\operatorname{Norm}(\bar T)/\bar T$, and
  $\omega_T(\sigma)$ is the class of $h^{-1}\sigma(h)$.
- `IsSplittingInvariant d i aData c` says that $c\in H^1(F,T)$ (`TorusH1 F K T`)
  is the class (`lcClass`) of a locally constant cocycle satisfying
  `IsSplittingCocycle`. This is $\lambda(T)$ for the splitting $d$ and the
  $a$-data.

## The term Δ_I

LS §3.2 define $\Delta_I(\gamma_H,\gamma_G)=\langle\lambda(T_{\mathrm{sc}}),s_T\rangle$.
Here $\lambda(T_{\mathrm{sc}})$ is computed in the simply connected cover
$G_{\mathrm{sc}}$ of the derived group, relative to an $F$-splitting of
$G_{\mathrm{sc}}$. The pairing is the Tate–Nakayama pairing of
$H^1(F,T_{\mathrm{sc}})$ with the image of $s_T$ in
$\hat T/Z(\hat G)$, the dual torus of $T_{\mathrm{sc}}$. $\Delta_I$ depends on
$(\gamma_H,\gamma_G)$ only through the torus $T$ that contains the image $\gamma_T$
of $\gamma_H$.

- `IsDeltaIValue F K a d aData sT v` takes `a : AlgebraicFundamentalGroup.Choice F G`
  (a maximal torus $T$, `a.torus`, and the cover $G_{\mathrm{sc}}$, `a.cover`, with
  the torus $T_{\mathrm{sc}}$, `a.scTorus`, over $T$). It says:
  - `d` is an $F$-splitting of $G_{\mathrm{sc}}$;
  - `aData` are $a$-data for the roots of $T$ (`IsADatum` for `rootFinset K a.inclusion`);
  - there are $a$-data `aSc` for $T_{\mathrm{sc}}$, a class $c$ and a fixed dual
    point $\kappa$ with: `aSc` takes the value $a_\alpha$ at the pullback of each
    root $\alpha$ of $T$ along $T_{\mathrm{sc}}\to T$ (`a.scToTorus`);
    $c$ satisfies `IsSplittingInvariant` for $T_{\mathrm{sc}}$, `d` and `aSc`;
    $\kappa$ is `scRestriction F K a sT`; and
    `HasTorusValue F K a.scTorus κ c v` holds.

  The pullback of roots is the bijection between the roots of $T$ in $G$ and those
  of $T_{\mathrm{sc}}$ in $G_{\mathrm{sc}}$, so the same $a$-data serve for both,
  as in LS.
- `exists_isDeltaIValue`: given the splitting, the $a$-data, their transport,
  a splitting invariant and the fixed restriction of $s_T$, a value exists. The
  proof takes the pairing value from `existsUnique_hasTorusValue` (local duality for
  tori, `torusDuality`) with `a.scPreimage_isTorus`.
- `deltaI F K a d aData sT` is a value satisfying `IsDeltaIValue` when one
  exists, and $1$ otherwise. `isDeltaIValue_deltaI` states that it satisfies
  `IsDeltaIValue` when a value exists.

## What is not proved here

These definitions are relations. The following facts from LS are not proved:
- the function in `IsSplittingCocycle` is a cocycle in $T(K)$ (LS 2.1–2.3);
- $\lambda(T)$ is independent of $h$, $e$ and $B$, so `IsSplittingInvariant`
  determines $c$ (LS 2.3.3);
- the dependence of $\lambda(T)$ on the splitting and the $a$-data
  (LS 2.3.1–2.3.2, Lemma 3.2.A);
- the existence of an $F$-splitting, of $a$-data and of $h$.

The facts about root homomorphisms and Tits elements listed in `TitsSection` are
also assumed, not proved. In particular, `IsSplittingCocycle` relies on $n(\omega)$
representing $\omega$, and on the Galois equivariance of $n$ for an $F$-splitting.
$\Delta_I$ is stated for nonarchimedean $F$ only, because the Library's
Tate–Nakayama duality for tori (`HasTorusValue`, `torusDuality`) is nonarchimedean.
The comparison of `HasTorusValue` with the sign conventions of Kottwitz's pairing
used by LS is not made here.
