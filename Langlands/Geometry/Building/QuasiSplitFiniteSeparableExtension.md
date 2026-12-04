# Scalar extension of the building of a quasi-split group along a finite separable extension

This module constructs the embedding of reduced buildings for a finite separable
extension `ℓ/k` that need not be Galois. It passes to a finite Galois extension
`K/k` that contains `ℓ` and splits the centralizer torus. It then proves that the
embedding sends the unadjusted Chevalley point of a pinning over `k` to the
unadjusted Chevalley point of the same pinning viewed over `ℓ`. On the apartment, the
embedding is affine. Its linear part is the ramification index of `ℓ/k` times the natural
cocharacter map.

## Rigidity of apartment points

* `KPApartmentData.eq_of_value_eq_of_span`: let `s` be a set of characters whose
  integral span contains every root of the inclusion. Two points `x` and `y` of
  an apartment are equal if, for each `χ ∈ s`, there is a rational point `g`
  with `x χ g = y χ g` and `y χ g` finite. The difference `x - y` is a vector
  `w` of `V(S)`, and `x χ g = y χ g + χ(w)` (`val_mk_vadd_apply`). So every
  `χ ∈ s` kills `w`. By linearity every root kills `w`, so `w` lies in the root
  annihilator and acts trivially.
* `SplitPinning.mem_span_simpleRoots_of_torusIso`: let `p` be a split pinning
  whose torus is identified with `S` by `eS`, and whose inclusion is `eS`
  followed by `j`. Then every root of `j` lies in the integral span of the
  transported simple roots of `p`. The root datum is transported along `eS`
  (`IsRootDatumOf.torusTransport`), and every root is an integral combination of
  simple roots (`RootPairing.Base.root_mem_span_int`).

## Cocharacters along a field tower

`cocharacterLattice.baseChange_comp_torusTowerIso`: for `k ⊆ E ⊆ K` and a cocharacter `ν` of
a commutative group scheme `T` over `k`, base change of `ν` to `K` followed by
`torusTowerIso k E K T : T_K ≅ (T_E)_K` is the base change of `ν` to `E` followed by its base
change to `K`. Base change of a cocharacter is the base change of the morphism, preceded by
the identification `Gm.commBaseChangeIso` of the base-changed multiplicative group. So the
statement reduces, by `torusTowerIso_hom_naturality`, to the same compatibility for these
identifications along the tower. That compatibility is
`StarActionFiniteStage.towerCharacterOf_baseChange` for the identity character of the
multiplicative group.

## The restricted pinning along the base change comparison

Let `k ⊆ ℓ ⊆ K` be a tower and `P : GaloisCompatiblePinningData k K G`. The
module `GaloisCompatiblePinningTower` restricts `P` to `ℓ` as `P.tower ℓ`, by
transport along `groupTowerIso k ℓ K G`. The building comparison below uses
instead the inverse of the transitivity isomorphism `towerBaseChangeIso k ℓ K G`
of `G ×ₖ K` with `(G ×ₖ ℓ) ×_ℓ K` (module `GaloisPointTowerBaseChange`). The two
isomorphisms have the same forward morphism
(`groupTowerIso_hom_eq_towerBaseChangeIso_inv`).

* `SplitPinning.rootVectorsGaloisCompatible_mapGroupIso_of_hom_eq`: whether the
  root vectors of `p.mapGroupIso φ` are Galois compatible depends only on
  `φ.hom`. Isomorphisms with equal forward morphisms are equal (`Iso.ext`).
* `GaloisCompatiblePinningData.baseChangeTower ℓ P :
  GaloisCompatiblePinningData ℓ K (baseChanged k ℓ G)` is `P.tower ℓ` with its
  split pinning (`baseChangeTowerPinning`) and simple-root maps
  (`baseChangeTowerRootMaps`) transported by `SplitPinning.mapGroupIso` and
  `NormalizedRootParametrization.mapGroupIso` along the inverse of
  `towerBaseChangeIso k ℓ K G`. Its torus, inclusion, torus identification and
  action on simple roots are those of `P.tower ℓ`. The inclusion identity
  `baseChangeTower_inclusion_eq` follows from `P.inclusion_eq` and
  `towerBaseChangeIso_square`. The root identity `baseChangeTower_action_root`
  follows from `characterTowerEquiv_galoisRepresentation`. Root-vector
  compatibility is transferred from `P.tower_rootVectors_compatible`. Root-map
  compatibility then follows by `SplitPinning.rootMapsGaloisCompatible_of_rootVectors`.

## The pinned extension and its Chevalley point

Here `k₀ ⊆ K₀` is a finite Galois extension and `P₀` a Galois-compatible pinning
over `K₀` of a group `G₀` over `k₀` with building data `B₀`.

* `normalizedSplitChevalleyOrigin_unitPoint`: the normalized split unadjusted
  point of `P₀` takes the value `0` at the unit point of each simple-root map. It
  follows from `chevalleyOrigin_value` and
  `SplitPinning.chevalleyApartmentOrigin_normalizedRootValue`.
* `IntegerValuationBuildingData.pinnedApartmentExtension_chevalleyPoint`: the
  apartment chart `pinnedApartmentExtension` sends the Chevalley point
  `B₀.chevalleyPoint` to the normalized split unadjusted point
  (`splitApartmentExtension_origin`).
* `IntegerValuationBuildingData.pinnedApartmentExtension_mk_vadd`: on a translate
  `w + x`, the chart is the translate of the image of `x` by `e` times
  `scalarExtensionDirection K₀ s₀ w`. Here `e` is the ramification index
  `henselianRamificationIndex hv₀ hH₀ K₀` and `s₀` is the factor of the inclusion of the
  maximal split torus of `B₀` through the torus of `P₀`
  (`splitApartmentExtension_mk_vadd`).
* `IntegerValuationBuildingData.exists_pinnedExtension_of_eq_chevalleyPoint` is
  `exists_pinnedExtension_of_eq` (module `PinnedGaloisBuildingExtension`) with two more
  conclusions. Take any apartment class `A` of the split torus at a valuation equal to the
  integer normalization of the prolonged valuation. The apartment chart of the embedding
  sends the Chevalley point to a point of `A` with the values of the normalized split
  unadjusted point. It sends the translate of the Chevalley point by `w` to a point whose
  values are those of the normalized split unadjusted point translated by `e` times
  `scalarExtensionDirection K₀ s₀ w`.

## The extension through a splitting field

Setting:

* `k` carries a surjective discrete valuation `v` with Henselian valuation ring.
  `G` is a smooth affine group scheme over `k` of finite type. `B` is building
  data for `G` over `(k, v)`.
* `K/k` is finite Galois, `ℓ` is an intermediate field (`IsScalarTower k ℓ K`),
  and `ℓ/k` is finite separable. The instances `FiniteDimensional ℓ K` and
  `IsGalois ℓ K` are also assumed. They hold automatically in this tower.
* `P` is a Galois-compatible pinning over `K`. Its descended torus represents
  the centralizer of the maximal split torus of `B` (`hj`) and is a closed
  subgroup (`hjc`).
* `C` is building data for `G ×ₖ ℓ` over `ℓ`, for the integer-normalized
  valuation `henselianExtensionValuation hv hH ℓ`. Its maximal split torus is a
  largest split subtorus `a` of the base change of the torus of `P` (`ha`). The
  map `a` followed by the base-changed inclusion is the inclusion of `C` (`hCa`).

Construction:

* `baseChangeTower_represents` and `baseChangeTower_isClosedSubgroup`: the
  inclusion of `P.baseChangeTower ℓ`, the base change of the inclusion of `P`,
  represents the centralizer of the maximal split torus of `C`
  (`IsLargestSplitSubtorus.torusCentralizer_baseChange_isRepresentedBy`) and is
  a closed subgroup.
* The map over `k` is `pinnedGaloisBuildingExtension` for `B` and `P`. Its
  target is the normalized split apartment `normalizedSplitChevalleyApartment`
  of `P`.
* The map over `ℓ` comes from `exists_pinnedExtension_of_eq_chevalleyPoint` for
  `C` and `P.baseChangeTower ℓ`. Its target is the transport of the same
  normalized split apartment to `(G ×ₖ ℓ) ×_ℓ K`, along the torus tower
  isomorphism and the inverse of `towerBaseChangeIso`. The two integer
  normalizations of the valuation on `K` agree
  (`henselianExtensionValuation_normalized_tower`). The image of its chart is the
  set of points fixed by `K ≃ₐ[ℓ] K`.
* `quasiSplitFiniteSeparableExtension` is `scalarExtensionThroughIteratedSplitTower`
  applied to these two maps. It is a `FiniteSeparableBuildingExtension B ℓ` with
  target `C`, the normalized valuation of `ℓ` and ramification index
  `henselianRamificationIndex hv hH ℓ`. Its embedding is injective and
  equivariant for `rationalExtend k ℓ G`.

## Results

* `quasiSplitFiniteSeparableExtension_apartmentMap`: every point of the apartment
  of `B` is sent to a point of the apartment of `C`. The chart image of the map
  over `k` is fixed by `K ≃ₐ[k] K`. After transport, the point is fixed by
  `K ≃ₐ[ℓ] K` (`RootFunctionFamily.galoisAction_tower_fixed_iff`), so it lies in
  the chart image of the map over `ℓ`. Injectivity of the map over `ℓ`
  identifies the two points.
* `quasiSplitFiniteSeparableExtension_chevalleyPoint`: the embedding sends the
  image in the reduced building of `B.chevalleyPoint hv hH P hj hjc` to the
  image of the Chevalley point of `P.baseChangeTower ℓ` in the apartment of `C`.
  The proof applies the injective map over `ℓ` to both sides. The left side
  becomes the transport of the normalized split unadjusted point of `P`
  (`scalarExtensionThroughIteratedSplitTower_comp`,
  `pinnedGaloisBuildingExtension_origin`). The right side becomes a point with
  the values of the normalized split unadjusted point of `P.baseChangeTower ℓ`.
  Both points take the value `0` at the unit points of the transported
  simple-root maps, on the transported simple roots. For the transported point,
  the unit point of a transported root map is the image of the original unit
  point (`NormalizedRootParametrization.mapGroupIso_unitPoint`), so
  `apartmentTransportEquiv_value` and `normalizedSplitChevalleyOrigin_unitPoint`
  apply. The transported simple roots span the roots, so
  `KPApartmentData.eq_of_value_eq_of_span` identifies the two points.

* `quasiSplitFiniteSeparableExtension_apartmentMap_vadd`: let `s0` be a morphism from the
  base change to `ℓ` of the maximal split torus `S` of `B` to the maximal split torus `S'`
  of `C`, compatible with the inclusions (`hs0`). Then the embedding sends the translate of
  the Chevalley point of `P` by `w ∈ V(S)` to the translate of the Chevalley point of
  `P.baseChangeTower ℓ` by the ramification index of `ℓ/k` times the image of `w` under
  `V(S) → V(S ×ₖ ℓ) → V(S')`. The second map is `cocharacterMapReal s0`, and the first is
  `splitCocharacterBaseChange`. The map is therefore affine on the apartment. Its linear
  part on the translation spaces is the ramification index times this natural cocharacter
  map. The proof again compares values at the unit points of the transported simple-root
  maps. The two values are the evaluations of the transported simple roots on two vectors
  of `V((T ×ₖ ℓ) ×_ℓ K)`. The first vector is the transport by `torusTowerIso` of `e(K/k)`
  times the derivative over `k`. The second is `e(K/ℓ)` times the derivative over `ℓ` of
  `e(ℓ/k)` times the cocharacter map. They agree (`towerDirection_eq`) by
  `cocharacterLattice.baseChange_comp_torusTowerIso`, `cocharacterLattice.baseChange_comp`,
  the factorization `splitPartFactor_comp` of `s0` through the torus of `P` and
  `henselianRamificationIndex_tower`.

The module does not prove that the construction is independent of `K`, of the pinnings,
or of the tori.

The private helper `rootFunctionValue` is evaluation of a root-function family
with the group as an explicit argument. The proof uses it to compare the
evaluations of one family presented over the two definitionally equal forms
`baseChanged ℓ K (baseChanged k ℓ G)` and
`(GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G)` of the
same group.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, constructs the
embedding of the building of a quasi-split group into the building of its base
change to a finite extension `ℓ/k`. It does so through the apartment of a
maximally split maximal torus `T`, using that `T ×ₖ ℓ` is again maximally split.
Any `k`-pinning of `G` is also an `ℓ`-pinning of `G ×ₖ ℓ`. The apartment map
sends the point `o` of the `k`-pinning to the point `o'` of the same pinning over
`ℓ`. For a Galois extension, the image of the apartment is the Galois-fixed part
of the larger apartment. The construction here realizes the embedding for a
finite separable `ℓ/k` through a finite Galois `K ⊇ ℓ` splitting `T`, by
comparing the images of the buildings over `k` and over `ℓ` in the building over
`K`. `quasiSplitFiniteSeparableExtension_chevalleyPoint` is the statement
`o ↦ o'` for this construction. In KP the apartments over `k` and over `ℓ` are built with
one valuation, the unique extension to `ℓ` of the valuation of `k`, and the linear part of
`A → A(T_ℓ)` is the natural inclusion `V(T) → V(T_ℓ)`. Here each field carries its own
integer-normalized valuation. The normalized valuation of `ℓ` is `e(ℓ/k)` times the extended
one, so the linear part becomes `e(ℓ/k)` times the natural cocharacter map
(`quasiSplitFiniteSeparableExtension_apartmentMap_vadd`).
