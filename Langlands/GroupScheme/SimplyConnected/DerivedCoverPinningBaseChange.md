# Base change of a pinning of the simply connected derived cover

The module `Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChange` extends the base
change of split pinnings (`Langlands.GroupScheme.Reductive.SplitPinningBaseChange`) to the pinned
simply connected cover of the derived subgroup. The declarations are in the namespace
`Langlands.GroupScheme.SplitPinning`.

## Setting

Let `G` be a group scheme over a field `k` with a split pinning `p`, let `d : D → G` be the
inclusion of the derived subgroup and `π : C → D` a simply connected cover, with
`h : IsSimplyConnectedDerivedCover d π`. The Library's `p.DerivedCoverPinning d π h` is a split
pinning of `C` whose torus is the scheme-theoretic preimage `T_sc` of the pinned torus `T` of `p`
(the torus `scTorus` of `p.derivedCoverChoice d π h`), with a bijection of root indices under
which the roots and coroots of `C` correspond, through `T_sc → T`, to those of `p`.

For a field extension `K / k` let `d_K`, `π_K` be the base changes of `d` and `π` along
`Spec K → Spec k`. They again form a simply connected cover of the derived subgroup of `G_K`; the
Library proves this as `IsSimplyConnectedDerivedCover.fieldBaseChange`, and this module uses it
for `h_K`.

## Declarations

- `DerivedCoverPinning.BaseChange K q p_K`, for a derived-cover pinning `q` of `p` and a base change
  `p_K : p.BaseChange K`: a base change `coverPinning` of the split pinning of `C` (in the sense of
  `SplitPinning.BaseChange`), an isomorphism `torusIso` of its torus with the preimage of the torus
  of `p_K` in `C_K` (the torus `scTorus` of `p_K.pinning.derivedCoverChoice d_K π_K h_K`) over the
  inclusions (`inclusion_eq`), such that each root and each coroot of `coverPinning` corresponds,
  through `T_sc,K → T_K`, to the root or coroot of `p_K` whose index is obtained by following the
  index bijections of `coverPinning`, `q` and `p_K` (`root_eq`, `coroot_eq`).
- `DerivedCoverPinning.BaseChange.indexEquiv`: that bijection of root indices, and
  `DerivedCoverPinning.BaseChange.simple_iff` (proved): it matches simple roots, from the
  corresponding properties of `coverPinning`, `q` and `p_K`.
- `DerivedCoverPinning.BaseChange.toDerivedCoverPinning`: the derived-cover pinning of `C_K` for
  `p_K` whose split pinning is `coverPinning.pinning` (`toDerivedCoverPinning_pinning`, by
  definition). A construction over `K` that takes a derived-cover pinning of `p_K` can thus be
  given the base change of the pinning of `C`, so that root points over `k` and over `K` are
  taken with respect to compatible pinnings.
- `rationalExtend_derivedMap` (proved): scalar extension of rational points `C(k) → C_K(K)` and
  `G(k) → G_K(K)` commutes with the composites `π ≫ d` and `π_K ≫ d_K`, by the naturality
  `rationalExtend_map`.

## Statement

`DerivedCoverPinning.BaseChangeExistsStatement.{u}`: for all fields `k`, `K` in universe `u` with
`Algebra k K`, every `G`, `D`, `C`, `p`, `d`, `π`, `h`, every derived-cover pinning `q` and every
base change `p_K` of `p`, the type `q.BaseChange K p_K` is nonempty. No hypothesis on the field
extension or on the groups is added. This module states the statement and does not prove it, and
no declaration of the module depends on it.

The expected argument is the following. The torus `T_sc` is the fibre product of `π ≫ d` and the
inclusion of `T`, and base change preserves fibre products (`subgroupIntersectionBaseChangeIso`),
so the base change of `T_sc` is the preimage of `T_K` in `C_K`; through the torus isomorphism of
`p_K` it is the preimage of the torus of `p_K`. A base change of the split pinning of `C` (an
element of `q.pinning.BaseChange K`, which `SplitPinning.BaseChangeExistsStatement` asserts to
exist) has as roots and coroots the base changes of those of `q.pinning`, and the root and coroot
identities of `q`, base changed along `Spec K → Spec k`, give `root_eq` and `coroot_eq`.

## Origin

Brylinski–Deligne, *Central extensions of reductive groups by `K₂`*, Publ. Math. IHÉS 94 (2001),
§6.1 (printed pp. 49–50), attach to a split reductive group `G` with split maximal torus `T` the
chain `G_sc → G_der → G` of the simply connected cover of the derived group, and the inverse image
`T_sc` of `T` in `G_sc`, a split maximal torus whose cocharacter group `Y_sc` maps to that `Y` of
`T`. The classification Theorem 6.2 (printed p. 50) of central extensions of `G` by `K₂` uses
`Y_sc → Y`. The pinned derived cover of the Library, a split pinning of `C` on the preimage
torus with roots and coroots matched to those of `p`, records this datum. In §11 (printed
pp. 72–78), 11.8–11.12 pull a central extension of `G` back to `G_sc`, describe the action of the
normalizer of `T` through the triple `(Q, E, φ)` and the extension of `Y_sc` attached to `G_sc`,
and compare the descriptions attached to different split maximal tori.

Conrad, *Reductive group schemes* (Autour des schémas en groupes I, Panoramas et Synthèses 42–43,
2014), defines split reductive groups (Definition 5.1.1, printed p. 136) and pinnings
(Definition 6.1.1, printed p. 186) over an arbitrary non-empty base scheme. Their conditions (a
split maximal torus `T ≃ D_S(M)`, root spaces free of rank one, constant roots and coroots, a
base and trivializing sections of the simple root spaces) are preserved by base change along
`S' → S`. This module considers that base change for `S' = Spec K → S = Spec k`, applied to the
pinned simply connected cover.

The groups `G(F_v)` over the completions of a global field `F`, and with them the change of field
`F → F_v`, enter the construction of the adelic central extension in Brylinski–Deligne §10.4 and
§10.7 (printed pp. 70–72).
