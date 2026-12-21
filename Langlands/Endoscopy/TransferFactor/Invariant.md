# The invariant inv(γ_H, γ_G) and the factor Δ_III₁

This module defines the term $\Delta_{III_1}$ (also written $\Delta_1$) of the
Langlands–Shelstad transfer factor for a quasi-split group. It follows
Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278, 1987),
§3.4, first paragraph and Definition (G quasi-split).

## Setting

$G$ is a group scheme over a field $F$, and `a : AlgebraicFundamentalGroup.Choice F G`
fixes:

- a maximal torus $T$ (`a.torus`, `a.inclusion`);
- a simply connected cover $G_{sc}$ of the derived group (`a.cover`), with its map
  `a.covering ≫ a.derivedInclusion` to $G$;
- the preimage $T_{sc}$ of $T$ in $G_{sc}$ (`a.scTorus`), with its maps
  `a.scInclusion` to $G_{sc}$ and `a.scToTorus` to $T$.

$K/F$ is a field extension and $\Gamma=$ `K ≃ₐ[F] K` acts on $K$-points by
`GaloisPoint.coefficientAction`. For the pairing, $F$ is a nonarchimedean local field
and $K$ a separable closure of $F$, so $\Gamma$ is the absolute Galois group. Then
`TorusH1 F K T_sc` is $H^1(F,T_{sc})$, computed with locally constant cocycles.
$F$-points are embedded into $K$-points by `GaloisPoint.extend`.

## Point maps

`coverPoints F K a`, `torusPoints F K a` and `scTorusPoints F K a` are the group
homomorphisms $G_{sc}(K)\to G(K)$, $T(K)\to G(K)$ and $T_{sc}(K)\to G_{sc}(K)$ given
by composition with the scheme morphisms above (`affinePointsTarget`).

## The invariant

In LS §3.4, $\gamma_H$ is an image of $\gamma_G\in G(F)$, and $\gamma\in T(F)$ is the
image of $\gamma_H$ under an admissible isomorphism. Then there is $h\in G_{sc}(K)$
with $h\gamma_Gh^{-1}=\gamma$. The cochain $v(\sigma)=h\,\sigma(h)^{-1}$ takes values
in $T_{sc}$, and $\operatorname{inv}(\gamma_H,\gamma_G)$ is its class in
$H^1(F,T_{sc})$. LS note that this class is well defined because $\gamma$ is strongly
regular.

- `IsInvariantCocycle F K a γG γT z`: for $F$-points $\gamma_G$ of $G$ and $\gamma_T$
  of $T$, the cocycle $z$ of $\Gamma$ in $T_{sc}(K)$ has this form. There is
  $h\in G_{sc}(K)$ whose image in $G(K)$ conjugates $\gamma_G$ to the image of
  $\gamma_T$, and the image of $z(\sigma)$ in $G_{sc}(K)$ is $h\,\sigma(h)^{-1}$ for
  every $\sigma\in\Gamma$.
- `IsInvariantClass F K a γG γT c`: $c\in$ `TorusH1 F K a.scTorus` is the class
  (`lcClass`) of a locally constant cocycle satisfying `IsInvariantCocycle`.

These are relations. Existence of $h$ and $z$, and independence of the class from
the choices, need $\gamma_T$ strongly regular and $\gamma_G$ stably conjugate to it.
This module does not prove either fact. Statements that use the invariant assume
them as hypotheses.

## The image of s_T and the pairing

LS pair $\operatorname{inv}(\gamma_H,\gamma_G)$ with the image of $s_T$ in
$\hat T_{ad}=\hat T/Z(\hat G)$, the torus dual to $T_{sc}$. That image is fixed by
$\Gamma$. Here $s_T$ enters as a homomorphism
`sT : Multiplicative (a.lattice K) →* ℂˣ`, a point of
$\hat T=\operatorname{Hom}(X_*(T_K),\mathbf C^\times)$. Its source is the image of
$s$ under the embedding of $\hat T$ in $\hat G$ that the admissible isomorphism
gives. This module does not construct that embedding.

- `scRestriction F K a sT` restricts $s_T$ to $X_*(T_{sc,K})$ along
  `a.corootMap K`, the map $X_*(T_{sc,K})\to X_*(T_K)$ induced by
  `a.scToTorus`. This restriction is the image of $s_T$ in the dual torus of
  $T_{sc}$.
- `existsUnique_hasTorusValue`: for a torus $T$ over $F$, a $\Gamma$-fixed point
  $\kappa$ of `fixedDual (torusAction F K T)` and $y\in H^1(F,T)$, exactly one
  $v\in\mathbf C^\times$ satisfies `HasTorusValue F K T κ y v`. This is the
  Tate–Nakayama pairing $\langle y,\kappa\rangle$. The proof takes the duality
  isomorphism of the Library's theorem `torusDuality`
  (`TorusDualityStatement`) and evaluates it.
- `IsDeltaIIIOneValue F K a γG γT sT v`: there are an invariant class
  $c$ (`IsInvariantClass`) and a $\Gamma$-fixed $\kappa$ equal to
  `scRestriction F K a sT` such that `HasTorusValue F K a.scTorus κ c v⁻¹`. In LS
  notation this says $v=\langle\operatorname{inv}(\gamma_H,\gamma_G),s_T\rangle^{-1}$.
- `exists_isDeltaIIIOneValue`: if an invariant class exists and the restriction of
  $s_T$ is $\Gamma$-fixed, then a value exists. The torus property of $T_{sc}$ is
  `a.scPreimage_isTorus`.
- `deltaIIIOne F K a γG γT sT` is a value satisfying `IsDeltaIIIOneValue`, chosen
  with `Classical.choose`, and $1$ when there is none.
  `isDeltaIIIOneValue_deltaIIIOne` says it is a value whenever one exists.

## Conventions

The pairing is the Library's `HasTorusValue`: an evaluation cup product followed by
the local invariant, computed over a finite Galois splitting field. The sign
conventions of LS, Kottwitz–Shelstad 1999 and Kottwitz–Shelstad 2012 for the
Tate–Nakayama pairing and for $\operatorname{inv}$ are compared in the note
`notes/endoscopy/transfer-factor-conventions.md`. The cocycle convention
$v(\sigma)=h\,\sigma(h)^{-1}$ is the one of LS §3.4.

The general (non-quasi-split) case of LS §3.4, with the torus
$U=(T_{sc}\times\bar T_{sc})/Z_{sc}$ and the relative invariant, is not part of this
module.
