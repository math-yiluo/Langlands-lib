# Invariance and positivity of the relative Tamagawa factor of a centre model

Let $F$ be a field, $\Gamma=\operatorname{Gal}(\bar F/F)$, $p:W\to\Gamma$ a
homomorphism, $B\le\mathrm{GL}_n(\mathbb C)\times W$ and
$Z\le\mathrm{GL}_n(\mathbb C)$. A [`CentreModel`](Global.md) `C : CentreModel p B Z`
describes $Z$ as the character group $\operatorname{Hom}(M,\mathbb C^\times)$ of
a finitely generated $\Gamma$-module $(M,\rho)$, through an isomorphism
`C.eval` which is a topological embedding into $(\mathbb C^\times)^M$, such that
conjugation by $b\in B$ on $Z$ is the action of $p(b_2)$ on characters. Its
relative Tamagawa factor `C.tau` is `tauOne C.ρ C.smooth`, the order of the
component group of the $\Gamma$-fixed characters divided by the order of the
localization kernel `kerOne`.

This module proves that `C.tau` does not depend on the model, provided every
element of $\Gamma$ is of the form $p(b_2)$ with $b\in B$, and that it is
positive.

## Main results

- `Elliptic.tauOne_pos` in [RegularOrbitalDataProof](../Elliptic/RegularOrbitalDataProof.md)
  gives `0 < tauOne ρ hρ` for a finitely generated $\Gamma$-module
  with open action kernel over a number field.
- `CentreModel.tau_eq`: if `hl : ∀ σ, ∃ b ∈ B, p b.2 = σ`, then
  `C.tau = C'.tau` for any two centre models `C C' : CentreModel p B Z`.
- `CentreModel.tau_pos`: `0 < C.tau`.

Auxiliary results: `shaMap` (the map of localization kernels in degree one
induced by a morphism of smooth representations), `card_absoluteSha_congr`
(isomorphic smooth representations have localization kernels of the same
order), `CentreModel.fixedHomeo`, `CentreModel.card_components_eq`,
`CentreModel.centreRepIso` and `CentreModel.kernelOrder_eq`.

## Proofs

**Positivity.** The component group is finite by the second clause of
`componentDuality` ([`Components`](../../Endoscopy/LocalDuality/Components.md))
and the localization kernel is finite by the first clause of `kerOneFacts`
([`KerOne`](KerOne.md)). Both orders are therefore positive, and so is their
quotient.

**Change of coordinates.** For two models `C` and `C'` the composite
`evalChange = C.eval.symm.trans C'.eval` is an isomorphism
$\operatorname{Hom}(M,\mathbb C^\times)\to\operatorname{Hom}(M',\mathbb C^\times)$
of groups. The key step `evalChange_action` says that it commutes with the
action of each $b\in B$: the `action` field of `C` and of `C'` both describe
the same element $b_1zb_1^{-1}$ of $Z$, so the transform of a character by
$p(b_2)$ in the first coordinates is sent to its transform in the second.
Since every $\sigma\in\Gamma$ is some $p(b_2)$, `evalChange` is
$\Gamma$-equivariant.

**Component groups.** Equivariance gives a homomorphism `fixedChange` between
the groups `fixedDual` of $\Gamma$-fixed characters. It is continuous because
both fixed groups carry the topology induced from $(\mathbb C^\times)^M$,
`C.inducing` identifies the topology of $Z$ with that topology, and
`C'.inducing.continuous` gives continuity back into the coordinates of `C'`.
Its inverse is the change in the other direction, so `fixedHomeo` is an
isomorphism of topological groups. A topological isomorphism maps the identity
component onto the identity component, so the indices of the identity
components agree (`Subgroup.index_map_equiv`), which is
`card_components_eq`.

**Localization kernels.** The additive version `charChange` of `evalChange`
is a $\mathbb Z$-linear isomorphism of the character groups
$M\to\mathbb C^\times$, equivariant for the contragredient actions by the key
step, so it is an isomorphism `centreRepIso` of the representations
`centreRep`. A morphism $f:A\to B$ of smooth representations maps a class in
$H^1$ that vanishes at every finite and real place to such a class, because
restriction along a decomposition map commutes with the coefficient map
(`map_coeffMap`, `cohomologyMap_map`); this gives `shaMap`. Functoriality
(`coeffMap_comp`, `coeffMap_id`) shows that the maps induced by an isomorphism
and its inverse are mutually inverse, so the localization kernels have the
same order (`card_absoluteSha_congr`, `kernelOrder_eq`).

`tau_eq` combines the two equalities of orders.
