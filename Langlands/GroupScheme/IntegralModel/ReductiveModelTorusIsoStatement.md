# Isomorphisms of reductive integral models adapted to integral maximal tori (statement)

Module `Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement` contains one
proposition definition and no proof:

- `Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement` (universe parameter
  `u`).

## The statement

Let `F` be a nonarchimedean local field with valuation ring `𝒪[F]` and residue field `𝓀[F]`.
Let `G` and `H` be connected reductive groups over `F`, and let `M` and `N` be integral models
of `G` and `H` over `𝒪[F]` (`IntegralModel ↥𝒪[F] F G`: affine flat finite-type group schemes
with a chosen identification `M.genericIso` of the generic fibre with `G`). Assume

- `M` and `N` are smooth (`IntegralModel.IsSmooth`), and their special fibres
  `M_{𝓀[F]}` and `N_{𝓀[F]}` are connected reductive;
- `T` and `S` are `𝒪[F]`-tori (`RelativeTorus.IsTorus`) with closed embeddings
  `i : T → M` and `j : S → N` of group schemes (`IsClosedSubgroup`), whose special fibres
  `i_{𝓀[F]}` and `j_{𝓀[F]}` are maximal tori of `M_{𝓀[F]}` and `N_{𝓀[F]}`
  (`IsMaximalTorus`);
- `τ : T_F ≅ S_F` is an isomorphism of the generic fibres of the tori and `f : G ≅ H` an
  isomorphism of groups over `F` such that

  `M.genericTorusMap T i ≫ f.hom = groupHom τ.hom ≫ N.genericTorusMap S j`,

  where `M.genericTorusMap T i : T_F → G` is the generic fibre of `i` followed by
  `M.genericIso`.

Then there is an isomorphism `f' : G ≅ H` satisfying the same equation
`M.genericTorusMap T i ≫ f'.hom = groupHom τ.hom ≫ N.genericTorusMap S j`, together with an
isomorphism of integral models `M.Iso N f'`: an isomorphism `M.group ≅ N.group` of group
schemes over `𝒪[F]` whose generic fibre, read through `M.genericIso` and `N.genericIso`, is
`f'`.

The statement does not require `f' = f`: in general `f` itself need not extend, since it may
differ from an extendable isomorphism by conjugation by a point of the adjoint torus of `S_F`
that is not integral. Such a conjugation is trivial on `S_F`, which is why the conclusion keeps
only the restriction `τ` to the tori.

## Provenance

The proposition is derived, not quoted: it is an integral, torus-adapted form of the
Isomorphism Theorem over the ring of integers of a finite unramified extension of `F`, followed
by Galois descent.

- Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*, Panoramas et Synthèses
  42–43 (2014), source `conrad-2014-reductive-group-schemes`.
  **Theorem 6.1.17** (the Isomorphism Theorem, PDF p. 197): over a non-empty scheme `S`, pinned
  split reductive `S`-groups are equivalent to based root data; every isomorphism of root data
  `R(G', T', M') ≃ R(G, T, M)` arises from an isomorphism `(G', T', M') ≃ (G, T, M)` of split
  groups, unique up to the action of `(T/Z_G)(S)`. **Corollary 5.2.14** (PDF p. 159): a reductive
  group over a henselian local ring with finite residue field is quasi-split and splits over a
  finite étale extension; applied to the tori `T` and `S`, this gives a finite unramified
  extension `E/F` over whose integers `𝒪_E` both tori split.

## Outline of a proof

1. Over `𝒪[F]` the smooth affine group `M.group` with connected reductive fibres is a reductive
   group scheme, and `T` is a maximal torus of it: its special fibre is maximal, and the ranks
   of the maximal tori of the two fibres agree. The same holds for `N` and `S`.
2. Choose a finite unramified Galois extension `E/F` such that `T` and `S` split over `𝒪_E`.
   Over `𝒪_E`, `(M, T)` and `(N, S)` are split reductive groups whose root data equal those of
   their generic fibres. Since `f` carries `T_F` to `S_F` through `τ`, the base change `f_E`
   induces an isomorphism `φ` of these root data, given on character lattices by `τ`, and `φ`
   commutes with the actions of `Gal(E/F)`.
3. By the Isomorphism Theorem there is an isomorphism `Φ : M_{𝒪_E} ≅ N_{𝒪_E}` carrying `T` to
   `S` through `τ` and inducing `φ`. For `σ ∈ Gal(E/F)` the conjugate `σΦ` induces `σφσ⁻¹ = φ`,
   so `σΦ = Φ ∘ Int(t_σ)` with `t_σ` in the adjoint torus `T_ad(𝒪_E)`, `T_ad = T/Z_M`. The map
   `σ ↦ t_σ` is a 1-cocycle; since `T_ad` is a smooth `𝒪[F]`-group with connected special
   fibre and `𝒪[F]` is henselian with finite residue field, Lang's theorem and Hensel's lemma
   make `H¹(Gal(E/F), T_ad(𝒪_E))` trivial. Hence `t_σ = u σ(u)⁻¹` for some `u ∈ T_ad(𝒪_E)`,
   and `Ψ = Φ ∘ Int(u)` is `Gal(E/F)`-equivariant.
4. Galois descent along `𝒪[F] → 𝒪_E` descends `Ψ` to an isomorphism `M.group ≅ N.group`. Its
   generic fibre `f'` agrees with `τ` on the tori because `Int(u)` is trivial on `T`, which gives
   the required equation.

## Lean form

The definition quantifies over the field `F` and all data listed above, takes every hypothesis
as an explicit premise and returns
`∃ f' : G ≅ H, Nonempty (M.Iso N f') ∧
  M.genericTorusMap T i ≫ f'.hom = CommGroupScheme.groupHom τ.hom ≫ N.genericTorusMap S j`.
Base changes along `𝒪[F] → 𝓀[F]` and `𝒪[F] → F` are written with
`GroupScheme.baseChange` and `CommGroupScheme.baseChange` of `Spec.algebraMap`.
