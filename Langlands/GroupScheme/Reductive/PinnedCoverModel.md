# The simply connected cover model of a pinned affine model

Module `Langlands.GroupScheme.Reductive.PinnedCoverModel`.

## Mathematical content

Let `M` be a pinned affine model (`AffinePinnedModel`): a split reductive group
`G = M.group` over `S = Spec R` (`R = M.ring`) with split maximal torus
`T = splitTorus S I`, coordinate root datum `P = M.rootDatum` on the character
lattice `I → ℤ`, a base of `P` and a pinning. Write `P_sc` for the simply connected
root datum of `P` (`SimplyConnectedRootDatum.rootDatum P`): the same roots, coroot
lattice the coroot span `ℤΦ^∨` of `P` and character lattice its dual.

The module builds a second pinned model `M.scCover` over the same ring `R`,
together with a homomorphism `M.scCoverHom : M.scCover.group ⟶ M.group`, and proves
that, when every geometric fibre of `G` is semisimple, this homomorphism is a central
isogeny out of a reductive group with simply connected geometric fibres. This is the
existence of the simply connected central cover for split pinned groups
(B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i), in the split case):

1. The Chevalley existence theorem over `ℤ` (`chevalleyIntegralExistence`) gives a
   split reductive group over `ℤ` whose coordinate root datum `Q` is equivalent to
   `P_sc`. Its scalar extension to `R` is `M.scCover`; the equivalence
   `P_sc ≃ Q` is `M.scCoverEquiv`.
2. The base of `M.scCover` is chosen so that its simple roots are the images of the
   simple roots of `M` under the equivalence, whenever this is possible; it is
   possible when the coroots of `P` span a sublattice of finite index, since then
   the base of `P` gives a base of `P_sc` (`SimplyConnectedRootDatum.base`).
3. Since the coroots of `Q` span its whole coweight lattice, `M.scCover.group` has
   simply connected geometric fibres.
4. When `ℤΦ^∨` has finite index, the inclusion `ℤΦ^∨ ⊆ ℤ^I` and the equivalence give
   a central isogeny of root data from `P` to `Q` (`M.scCoverRootDatumIsogeny`);
   its map on character lattices restricts a character of `T` to `ℤΦ^∨` and
   transports it to `Q` (`M.scCoverWeightMap`). The split isogeny theorem over an
   affine base (`affineSplitIsogenyTheorem`) realizes it by an isogeny
   `M.scCover.group ⟶ M.group` carrying the split torus into the split torus.
5. Centrality is checked fibre by fibre (`reductiveFibrewiseCentralIsogeny`): over
   each residue field the isogeny realizes a central root-datum isogeny, hence is
   central (`isCentralIsogeny_baseChange_of_field`).

When `ℤΦ^∨` has infinite index no geometric fibre of `G` is semisimple; the
covering homomorphism is then defined as the trivial homomorphism, and under the
semisimplicity hypothesis this case occurs only over the empty base.

## Declarations

- `isReduced_rootDatum`: the coordinate root datum of a pinned model is reduced
  (instance).
- `IntegralCoverData M`: integral Chevalley data over `ℤ` (as `ULift ℤ`) with root
  index `M.rootIndex`, an equivalence from `P_sc` to its root datum, maximality of
  the split torus over every field and the fibrewise root datum.
  `nonempty_integralCoverData` proves it exists; `integralCoverData M` is a choice.
- `IntegralCoverData.maximal`: the split torus is fibrewise maximal.
- `IntegralCoverData.basis`: the base of the integral root datum (the transported
  base when one exists, otherwise a chosen base); `IntegralCoverData.basis_support`:
  if `(I → ℤ) ⧸ ℤΦ^∨` is finite, its support is the image of `M.basis.support`
  under the equivalence.
- `IntegralCoverData.model`: the corresponding pinned model over `ULift ℤ`.
- `uliftIntAlgebra R`: the `ULift ℤ`-algebra structure of a commutative ring.
- `scCover M`: the scalar extension of `(integralCoverData M).model` to `M.ring`;
  `scCover_ring`, `scCover_rootIndex`, `scCover_rootDatum` record its ring, root
  index and root datum.
- `scCoverEquiv M : RootPairing.Equiv P_sc M.scCover.rootDatum`.
- `scCover_basis_support`: under finite index of `ℤΦ^∨`, the simple roots of
  `M.scCover` are the images of those of `M` under `scCoverEquiv`.
- `scCover_isFibrewiseSimplyConnected`: `M.scCover.group` has simply connected
  geometric fibres.
- `scCoverWeightMap M : (M.coordinates → ℤ) →ₗ[ℤ] (M.scCover.coordinates → ℤ)`:
  restriction to `ℤΦ^∨` followed by the equivalence.
- `scCoverRootDatumIsogeny M hfin`: the central root-datum isogeny of degree `1`
  from `P` to `M.scCover.rootDatum`, with `scCoverRootDatumIsogeny_weightMap` and
  `scCoverRootDatumIsogeny_isCentral`.
- `exists_scCoverHom M hfin`: an isogeny `φ : M.scCover.group ⟶ M.group` and a torus
  map `τ` with `M.scCover.inclusion ≫ φ = τ ≫ M.inclusion` and character formula
  `∏ⱼ τ(x)ⱼ ^ mⱼ = ∏ⱼ xⱼ ^ (scCoverWeightMap m)ⱼ`.
- `scCoverHom M`: the covering homomorphism (the isogeny of `exists_scCoverHom`
  when `ℤΦ^∨` has finite index, the trivial homomorphism otherwise);
  `scCoverTorus M hfin` its torus map; `scCoverHom_eq`, `scCoverHom_isIsogeny`,
  `scCoverHom_torus`, `scCoverTorus_characters` record the properties above.
- `finite_corootSpan_quotient`: a semisimple geometric fibre forces finite index
  of `ℤΦ^∨`.
- `scCoverHom_isCentralIsogeny M hss`: if every geometric fibre of `M.group` is
  semisimple, `M.scCoverHom` is a central isogeny.
