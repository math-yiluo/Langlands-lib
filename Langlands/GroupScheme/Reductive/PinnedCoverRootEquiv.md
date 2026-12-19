# Equivalences of root data lifted to simply connected root data

Module `Langlands.GroupScheme.Reductive.PinnedCoverRootEquiv`.

## Mathematical content

Let `P = (X, R, Y, R^∨)` be a root datum with finitely many roots. Its simply connected root
datum (module `Langlands.LinearAlgebra.SimplyConnectedRootDatum`) is
`P_sc = (Hom(ℤR^∨, ℤ), R, ℤR^∨, R^∨)`, where `ℤR^∨ ⊆ Y` is the coroot lattice. Characters
map to it by restriction to the coroot lattice: `weightMap P : X → Hom(ℤR^∨, ℤ)`.

**Linear algebra.** Let `θ : P ≃ Q` be an equivalence of root data. Its coweight map
`θ^∨ : Y_Q → Y_P` sends each coroot of `Q` to a coroot of `P`, and every coroot of `P` arises
this way. So `θ^∨` restricts to an isomorphism `ℤR_Q^∨ ≅ ℤR_P^∨` of coroot lattices. With
its dual on weights and the same bijection of roots, this restriction is an equivalence
`P_sc ≃ Q_sc`. It is compatible with restriction of characters: for every character `x` of
`P`, restricting `θ(x)` to `ℤR_Q^∨` gives the transport of the restriction of `x`. This is
the transpose identity `⟨θ(x), y⟩ = ⟨x, θ^∨(y)⟩`.

**Cover models.** For a pinned affine model `M` (`Langlands.GroupScheme.AffinePinnedModel`),
the simply connected cover model `M.scCover` (module
`Langlands.GroupScheme.Reductive.PinnedCoverModel`) has a root datum identified with
`(M.rootDatum)_sc` by `M.scCoverEquiv`. Its character map is
`M.scCoverWeightMap = M.scCoverEquiv ∘ weightMap`. When the coroots span a sublattice of
finite index, the chosen base of `M.scCover` is the image of the base of `M`. The module
proves:

> Let `M`, `N` be pinned affine models whose coroot lattices have finite index, and let
> `θ : N.rootDatum ≃ M.rootDatum` be an equivalence of root data whose bijection of roots
> matches the chosen bases. Then there is an equivalence
> `θ' : N.scCover.rootDatum ≃ M.scCover.rootDatum` whose bijection of roots matches the
> chosen bases, with `θ' ∘ N.scCoverWeightMap = M.scCoverWeightMap ∘ θ` on characters.

This lifting of isomorphisms of based root data to the simply connected root data is
part of the functoriality of simply connected central covers (B. Conrad, *Reductive group
schemes*, 2014, Exercise 6.5.2). The equivalence is
`θ' = M.scCoverEquiv ∘ (θ)_sc ∘ N.scCoverEquiv⁻¹`.

## Declarations

In namespace `Langlands.LinearAlgebra.SimplyConnectedRootDatum`:

- `map_corootSpan θ`: the coweight map of `θ : P ≃ Q` maps the coroot lattice of `Q`
  onto that of `P`.
- `corootSpanMap θ`: the restricted coweight map `ℤR_Q^∨ → ℤR_P^∨`;
  `corootSpanMap_apply` is its value as an element of `Y_P`, and
  `bijective_corootSpanMap` says it is bijective.
- `mapEquiv θ : RootPairing.Equiv (rootDatum P) (rootDatum Q)`: the induced
  equivalence. Its weight map is the dual of `corootSpanMap θ`, its coweight map is
  `corootSpanMap θ`, and its root bijection is that of `θ` (`mapEquiv_indexEquiv`).
- `mapEquiv_weightMap θ x`:
  `(mapEquiv θ).weightMap (weightMap P x) = weightMap Q (θ.weightMap x)`.

In namespace `Langlands.GroupScheme.AffinePinnedModel`:

- `exists_scCover_rootEquiv M N hfinM hfinN θ hθ`: the statement displayed above. The
  hypotheses `hfinM`, `hfinN` say that the coroots span sublattices of finite index. The
  hypothesis `hθ` says that `θ` maps the support of the base of `N` exactly onto the
  support of the base of `M`.
