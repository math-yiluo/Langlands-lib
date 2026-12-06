# Galois-compatible pinnings restricted to an intermediate field

Let `k ⊆ ℓ ⊆ K` be a tower of fields with `IsScalarTower k ℓ K`, and let `G` be
a group scheme over `k` with affine structure morphism. Write `G_ℓ`, `G_K` and
`(G_ℓ)_K` for the canonical base changes. A `GaloisCompatiblePinningData k K G`
(module `QuasiSplitCompatiblePinning`) is a split pinning of `G_K` together with a
torus and an inclusion over `k`, an action of `Aut_k(K)` on the simple roots, and
simple-root vectors and normalized simple-root maps compatible with that action.
It is how the Library encodes a `k`-pinning of a quasi-split group.

This module proves that such data restricts to the intermediate field `ℓ`. The
main construction is `GaloisCompatiblePinningData.tower ℓ`, of type
`GaloisCompatiblePinningData ℓ K (G_ℓ)`. All of its fields are carried from `G_K`
to `(G_ℓ)_K` by the tower isomorphism `groupTowerIso k ℓ K G : G_K ≅ (G_ℓ)_K`
(module `GaloisPinningBaseChange`). The action is restricted from `Aut_k(K)`
to `Aut_ℓ(K)`. No finiteness, separability or Galois hypothesis is placed on
the fields.

## Transport of a split pinning along a group isomorphism

Let `F` be a field, `H` and `H'` group schemes over `F` with affine structure
morphisms, `p : SplitPinning H`, and `f : H ≅ H'`. The transported pinning is the
Library's `SplitPinning.mapGroupIso p f` (module `PinningGroupIsoTransport`). It
keeps the torus, root datum, root index and base of `p`, its inclusion is
`p.inclusion ≫ f.hom`, and its simple-root vectors are the images of those of `p`
under the differential of `f`. This module adds the following around it.

* `characterLattice.congr_refl` and `characterLattice.congr_trans`: character
  transport along the identity isomorphism is the identity, and transport along
  a composite is the composite of the transports.
* `SplitPinning.mapGroupIso_rootVector_field`: the simple-root vector of `a` in
  `p.mapGroupIso f` is `Lie.targetMapLinear f.hom F` of the original one, with
  the field `F` itself as coefficient ring. This holds by definition. The
  Library's `SplitPinning.mapGroupIso_rootVector` states the same with
  coefficient ring `CommRingCat.of F`.
* `SplitPinning.mapGroupIsoAction`: an action `Γ →* Equiv.Perm p.base.support`,
  read on the base of the transported pinning, which is the same base.
* `SplitPinning.NormalizedRootParametrization.mapGroupIso`: a normalized
  simple-root map `x` of `p` at `a`, followed by `f.hom`, is a normalized
  simple-root map of `p.mapGroupIso f` at `a`. Its image is the root subgroup
  of the new inclusion, by `RelativeRoot.subgroup_comap_of_transport`. It stays
  torus-equivariant, and its derivative is the transported root vector, by
  `Lie.targetMapLinear_comp`. `mapGroupIso_hom` records the map.
  `mapGroupIso_unitPoint`: its unit point is the image under `f.hom` of the
  unit point of `x`.

## Semilinear Lie transport along a tower

Restriction of automorphisms `σ ↦ σ.restrictScalars k` is Mathlib's group
homomorphism `AlgEquiv.restrictScalarsHom k : (K ≃ₐ[ℓ] K) →* (K ≃ₐ[k] K)`.

* `SplitPinning.rootVectorsGaloisCompatible_mapGroupIso`: let `G'` be a
  group scheme over `ℓ`, `p` a split pinning of a group `H` over `K`, and
  `f : H ≅ G'_K`. Suppose the semilinear Lie map
  `Lie.baseChangeGaloisEquiv ℓ K G' σ` sends the image under `f` of the
  simple-root vector of `a` to the image of the simple-root vector of `ρ σ a`.
  Then the simple-root vectors of `p.mapGroupIso f` are Galois compatible
  (`SplitPinning.RootVectorsGaloisCompatible`) for the action
  `p.mapGroupIsoAction f ρ`.
* `Lie.kernelBaseChange_groupTowerIso`: the Lie algebra of `G_K` with
  coefficients in `K` can be identified with Lie kernel points of `G` in two
  ways. One is `Lie.kernelBaseChangeLinearEquiv k K G K`. The other is the
  differential of `groupTowerIso k ℓ K G`, followed by
  `Lie.kernelBaseChangeLinearEquiv ℓ K (G_ℓ) K` and
  `Lie.kernelBaseChangeLinearEquiv k ℓ G K`. The two agree. The proof compares
  the underlying morphisms of schemes: both are the given point followed by the
  projection to `G`, because the tower isomorphism followed by the two
  projections is the projection of `G_K` (`baseChangeCompIso_inv_fst`).
* `Lie.baseChangeGaloisEquiv_groupTowerIso`: for `σ ∈ Aut_ℓ(K)`, the
  differential of `groupTowerIso k ℓ K G` intertwines
  `Lie.baseChangeGaloisEquiv k K G (σ.restrictScalars k)` with
  `Lie.baseChangeGaloisEquiv ℓ K (G_ℓ) σ`. Both sides are compared after the two
  injective identifications above. The proof combines
  `Lie.kernelBaseChangeLinearEquiv_naturality` with
  `Lie.kernelBaseChange_groupTowerIso`.
* `SplitPinning.rootVectorsGaloisCompatible_groupTowerIso`: if the simple-root
  vectors of a split pinning `p` of `G_K` are compatible for `Aut_k(K)` and an
  action `ρ`, then the simple-root vectors of
  `p.mapGroupIso (groupTowerIso k ℓ K G)` are compatible for `Aut_ℓ(K)` and
  the restricted action `ρ.comp (AlgEquiv.restrictScalarsHom k)`.

## The restricted data

Let `P : GaloisCompatiblePinningData k K G`.

* `towerPinning ℓ` is `P.pinning.mapGroupIso (groupTowerIso k ℓ K G)`.
* `towerTorusIso ℓ` is `P.torusIso` followed by
  `torusTowerIso k ℓ K P.torus`. It identifies the pinning torus with the base
  change to `K` of `P.torus ×ₖ ℓ`.
* `tower_inclusion_eq`: the inclusion of `towerPinning ℓ` is `towerTorusIso ℓ`
  followed by the base change to `K` of the base change to `ℓ` of
  `P.inclusion`. It follows from `P.inclusion_eq` and `torusTowerIso_square`.
* `towerAction ℓ` is `P.action` restricted along
  `AlgEquiv.restrictScalarsHom k`.
  `tower_action_root` transports the root identity `P.action_root` through the
  torus tower isomorphism. The step uses
  `characterTowerEquiv_galoisRepresentation`, which identifies the Galois
  representation on the characters of `T_K` for `σ.restrictScalars k` with the
  one on the characters of `(T_ℓ)_K` for `σ`.
* `tower_rootVectors_compatible` is
  `SplitPinning.rootVectorsGaloisCompatible_groupTowerIso` applied to
  `P.rootVectors_compatible`.
* `towerRootMaps ℓ` carries each normalized simple-root map of `P` by
  `NormalizedRootParametrization.mapGroupIso`.
  `tower_rootMaps_compatible` follows from the previous items by
  `SplitPinning.rootMapsGaloisCompatible_of_rootVectors` (module
  `SteinbergCompatibleRootMaps`).
* `tower ℓ : GaloisCompatiblePinningData ℓ K (G_ℓ)` assembles these fields,
  with torus `P.torus ×ₖ ℓ` and inclusion the base change of `P.inclusion` to
  `ℓ`. The lemmas `tower_pinning`, `tower_torus` and `tower_inclusion` record
  its fields.
* `tower_rootMaps_unitPoint`: the unit point of the restricted simple-root map
  at `a` is the image under `groupTowerIso k ℓ K G` of the unit point of
  `P.rootMaps a`.

The module uses one local instance stating that the base change of an affine
group scheme along a field extension has affine structure morphism. The generic
lemmas take this instance as an argument.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, constructs the
embedding of apartments `A → A(T_ℓ)` for a connected reductive quasi-split group
`G` and a finite extension `ℓ/k`. It uses the observation that any `k`-pinning
of `G` is also an `ℓ`-pinning of `G ×ₖ ℓ`. The two Chevalley points of the
pinning, in the apartments over `k` and over `ℓ`, are then compared. This module
formalizes that observation for the Library's encoding of a `k`-pinning of a
quasi-split group by a `GaloisCompatiblePinningData k K G` over a field `K`
splitting the group. Restricting the pinning to `ℓ` amounts to transporting it
along the transitivity isomorphism of base change `G ×ₖ K ≅ (G ×ₖ ℓ) ×_ℓ K` and
restricting the Galois action from `Aut_k(K)` to `Aut_ℓ(K)`. The compatibility
of the two semilinear Lie maps along the tower is the standard transitivity of
base change. It is proved here from the construction of the Lie algebra as the
kernel of the map from dual-number points.

The first-projection calculation uses `StarActionFiniteStage.groupTowerIsoOf_inv_projection`.
