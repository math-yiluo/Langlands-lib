# The largest split subtorus of a Galois pinning torus is a maximal split torus

This module works with a Galois pinning `d : GaloisPinningData k K G` (defined in
`Langlands.GroupScheme.Reductive.StarAction`). Here `k ⊆ K` are fields in universe `u`, `G/k`
is a group scheme with `IsAffineHom G.X.hom`, `d.torus` is a commutative group over `k` with a
homomorphism `d.inclusion : d.torus → G` over `k`, and over `K` the torus is split and maximal.
The data also carry a reduced root datum of `(G_K, d.torus_K)` and a base `d.base` of it.

The main result is a classical fact about quasi-split groups. Suppose the ordinary Galois
action on the root datum preserves the chosen base, as it does when the base is that of a Borel
subgroup defined over `k`. Then the largest split subtorus `S` of `d.torus` is a maximal split torus of
`G`, and everything centralizing `S` lies in `d.torus`. The proof is the usual one: the sum of
the positive coroots is a regular cocharacter of `d.torus_K` that the Galois group fixes, so it is
defined over `k` and factors through `S`. Its centralizer is `d.torus`, so the centralizer of `S`
is `d.torus`.

## Ground-field properties of the pinned torus

These hold for every `d`, and need no hypothesis on the Galois action.

- `isTorus_torus`: `d.torus` is a torus over `k` (`IsTorus`), split over `K` by `d.isSplitTorus`.
- `isAffine_torus`: `d.torus` is affine over `k`, by `SplittingAssembly.isAffine_of_isTorus`.
- `isClosedSubgroup_inclusion` (for `G` affine): `d.inclusion` is a closed subgroup over `k`.
  Over `K` it is closed, because it is the inclusion of a maximal torus (`d.isMaximalTorus`).
  `IsClosedSubgroup.of_baseChange_of_isAffine` descends closedness along the faithfully flat
  morphism `Spec K → Spec k` (`fieldExtension_fpqc`).
- `locallyOfFiniteType_torus` (for `G` affine and locally of finite type): the torus is locally
  of finite type over `k`. It is the closed immersion `d.inclusion` followed by the structure
  morphism of `G`.

## The Galois-fixed positive coroot sum

From now on `G` is also locally of finite type, so `d.galoisAction : Gal(K/k) →* Aut(rootDatum)`
is defined. It acts on characters and cocharacters of `d.torus_K` through the Galois action on
the lattices of the `k`-torus. The hypothesis on the Galois action is

    hd : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut,

which says that every `d.galoisAction σ` permutes the simple roots of `d.base`.

- `galoisRepresentation_positiveCorootSum`: given `hd`, the Galois representation on
  `X_*(d.torus_K)` fixes `BasedBorelExponent.positiveCorootSum d.rootDatum d.base`, the sum of
  the positive coroots. *Proof.* `BasedBorelExponent.positiveCorootSum_coweightMap` says that an
  equivalence of root data matching the two bases carries one positive coroot sum to the other.
  Applied to `d.galoisAction σ⁻¹`, it fixes the sum under the coweight map of
  `d.galoisAction σ⁻¹`. By definition that coweight map is the Galois representation of
  `(σ⁻¹)⁻¹ = σ` (`IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_coweightMap`).
- `exists_regularCocharacter` (for `K/k` Galois and `G` affine): given `hd`, there is a
  cocharacter `ν` of `d.torus` over `k` whose base change to `K` is regular,
  `IsRegularCocharacter`. That is, every root of `(G_K, d.torus_K)` pairs nontrivially with it.
  *Proof.* The positive coroot sum is Galois invariant. `galoisInvariantLattices` says that
  base change from `X_*(d.torus)` onto the Galois invariants of `X_*(d.torus_K)` is bijective.
  So the sum is the base change of some `ν`. Every root of `G_K` is a root of the root datum,
  and the pairing of the datum is the lattice pairing (`d.isRootDatum`).
  `BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero` says that every root pairs
  nontrivially with the positive coroot sum.

## Centralizers

- `centralizer_le_range` (for `G` affine): let `ν` be a `k`-cocharacter of `d.torus` whose base
  change is regular. Then the dynamic centralizer of `ν ≫ d.inclusion` lies in the range of
  `d.inclusion`. *Proof.* `SubgroupFunctor.le_range_of_baseChange_le` reduces this to the same
  inclusion after base change to `K`. That base change is a faithfully flat quasi-compact
  surjection, and `d.inclusion` is a monomorphism because it is a closed immersion. Over `K`,
  `centralizer_comp_eq_range_of_isRegular` says that the centralizer of a regular cocharacter of
  a split maximal torus of the connected reductive group `G_K` is that torus. The following
  results identify this with the base change of the ground-field inclusion:
  `cocharacterLattice.groupHom_baseChange_dynamic`, `Dynamic.baseChangeCocharacter_comp`,
  `Dynamic.centralizer_baseChange` and `SubgroupFunctor.range_baseChangeHom`.
- `torusCentralizer_le_range` (for `K/k` Galois and `G` affine): given `hd` and a largest split
  subtorus `i : S → d.torus` (`IsLargestSplitSubtorus i`), the centralizer of `i ≫ d.inclusion`
  lies in the range of `d.inclusion`. *Proof.* Take `ν` from `exists_regularCocharacter`. `Gm`
  is a split torus (`isSplitTorus_gm`), so the universal property of the largest split
  subtorus factors `ν` through `S`. Then `torusCentralizer_le_dynamicCentralizer` puts the
  centralizer of `i ≫ d.inclusion` inside the dynamic centralizer of `ν ≫ d.inclusion`, and
  `centralizer_le_range` finishes.
- `isMaximalSplitTorus_comp` (same hypotheses): `i ≫ d.inclusion` is a maximal split torus of
  `G`. *Proof.* A largest split subtorus is maximal split in `d.torus`
  (`IsLargestSplitSubtorus.isMaximalSplitTorus`). `d.inclusion` is a closed subgroup, and the
  centralizer of `i ≫ d.inclusion` lies in its range. So
  `IsMaximalSplitTorus.comp_of_torusCentralizer_le_range` applies.

## Provenance

This module adds no definitions. Its theorems are derived from the Library results named
above. Mathematically, `isMaximalSplitTorus_comp` and `torusCentralizer_le_range` are the
standard facts about a quasi-split group with a maximal torus `T` inside a Borel subgroup defined
over the ground field. The maximal split subtorus of `T` is a maximal split torus of the group,
and its centralizer is `T`. The proof here goes through the Galois-invariant regular cocharacter
`ρ^∨`, the sum of the positive coroots.
