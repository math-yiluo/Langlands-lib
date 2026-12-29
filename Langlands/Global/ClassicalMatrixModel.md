# The split groups `Sp_{2n}` and `SO_{2n+1}` in characteristic zero

This module realizes the split symplectic group `Sp_{2n}` and the split odd special
orthogonal group `SO_{2n+1}` over a characteristic-zero field `K` as group schemes over `Spec K`, and ties
their points over the completions of a number field to the Library's local matrix
models `SplitBC.points b n` (module `Langlands.Endoscopy.Classical.SplitBC`), together
with the standard parabolic, Levi and unipotent subgroups. These are the split groups
`G` of J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups* (AMS Colloquium Publications 61, 2013), §1.2, for the families
`Sp(2n)` and `SO(2n+1)`, in the matrix realization by the antidiagonal Gram matrix
`SplitBC.gram b n` of the local models.

The bilinear equations, determinant cut, block intersections and comparison
with `SplitBC.points` make sense over arbitrary fields. In characteristic two
these odd bilinear equations need not define the split special orthogonal group
of a quadratic form. The classical interpretation of the groups and their
standard subgroups here uses Arthur's field hypothesis (§1.2, p. 6). This
includes every completion of a number field, also at primes above 2.

## The group schemes

- `splitBC K b n` is `FormIsometry.groupScheme (SplitBC.gram b n K) (b = .oddSO)` (module
  `Langlands.GroupScheme.FormIsometry`): the isometry group scheme of the Gram matrix
  `SplitBC.gram b n K`, cut by the determinant exactly for the odd orthogonal family.
- `gram_map_eq`: the Gram matrix has entries `0` and `±1`, so its images under ring maps
  `K →+* S` and `L →+* S` agree.
- `mem_points_iff` unfolds membership in `SplitBC.points b n L` to the two matrix
  conditions `gᵀ J g = J` and (for `.oddSO`) `det g = 1`.
- `map_mem_subgroup_iff φ g`: for a field `L`, a commutative `K`-algebra `A` and a ring
  isomorphism `φ : L ≃+* A`, the entrywise image of `g ∈ GL_N(L)` is a point of
  `splitBC K b n` over `A` (an element of `FormIsometry.subgroup`) exactly when
  `g ∈ SplitBC.points b n L`.
- `subgroup_eq_points K b n L`: for a field extension `L` of `K` the points of
  `splitBC K b n` over `L` are exactly `SplitBC.points b n L`.

## Standard parabolic subgroup schemes

For a flag of cuts `c : EvenOrthogonal.Cuts n`, `cutWeight b n c` is the weight function
`-SplitBC.cutLabel b c`. The block subgroups of `GL_N` for this weight are those of the
block shape `shape (SplitBC.cutLabel b c)` used by the local standard parabolics:
an entry `(i, j)` of the block parabolic vanishes when the label of `j` is smaller than
that of `i`. `standardParabolic K b n c`, `standardLevi K b n c` and
`standardUnipotent K b n c` are the corresponding subgroup schemes
`FormIsometry.parabolic`, `FormIsometry.levi` and `FormIsometry.unipotent`, with the
closed inclusions `standardParabolicHom` (into `splitBC K b n`), `standardLeviHom` and
`standardUnipotentHom` (into the parabolic).

## Points over the completions of a number field

Let `K` be a number field and `i : Place K`, with completion `placeCompletion K i`. For
a topological field `L` and a ring isomorphism `φ : L ≃+* placeCompletion K i` that is
continuous with continuous inverse:

- `glEquiv i φ hφ hφ'` is the entrywise isomorphism of topological groups
  `GL_N(L) ≃ GL_N(K_i)`.
- `pointsHomeomorph i φ hφ hφ'` is the isomorphism of topological groups from
  `SplitBC.points b n L` onto the points `PlaceGroupPoints K (splitBC K b n) i` (module
  `Langlands.Global.AdelicGroupLocalPoints`). It restricts `glEquiv` to the matrix model
  and the isometry subgroup (by `map_mem_subgroup_iff`) and composes with the inverse of
  `FormIsometry.affinePointsHomeomorph`.
- `affinePointsEquiv_pointsHomeomorph`: the matrix of the image of `g` is the entrywise
  image of `g` under `φ`; `map_eq_glRingEquiv` identifies this entrywise map with
  `glRingEquiv φ`.
- `pointsHomeomorph_mem_parabolic_iff`, `pointsHomeomorph_mem_levi_iff` and
  `pointsHomeomorph_mem_unipotent_iff`: the image of `g` lies in the image of the points
  of `standardParabolic`, `standardLevi` or `standardUnipotent` exactly when `g` lies in
  `(shape (SplitBC.cutLabel b c)).parabolic L`, `.leviSubgroup L` or
  `.unipotentSubgroup L`. The proofs combine `FormIsometry.mem_range_parabolicHom_iff`,
  `FormIsometry.mem_range_levi_iff` and `FormIsometry.mem_range_unipotent_iff` with the
  transport lemmas `glRingEquiv_mem_blockParabolicSubgroup_iff` (and its Levi and
  unipotent versions) and the descriptions `SelfDualBlocks.mem_parabolic_iff`,
  `mem_leviSubgroup_iff` and `mem_unipotentSubgroup_iff` of the block shape subgroups
  for the monotone labels `SplitBC.cutLabel b c`.

## Finite places

For a finite place `v`, `CompletionPadic.padicField v` is the `p`-adic field whose
carrier is the completion `K_v`. `finiteCompletionEquiv v` is the identity of `K_v`,
viewed as a ring isomorphism from this carrier to `placeCompletion K (.inr v)`;
`continuous_finiteCompletionEquiv` and `continuous_finiteCompletionEquiv_symm` prove
it continuous in both directions for the canonical topology of the `p`-adic field
(through `CompletionPadic.completion_topology_eq`).

For a `p`-adic field `F` (with its canonical topology, the scoped instance of
`Langlands.PadicField.CanonicalLocalField`) and a ring isomorphism
`eF : F.Carrier ≃+* placeCompletion K (.inr v)` continuous in both directions,
`finitePointsHomeomorph v F eF heF heF'` is `pointsHomeomorph` for `φ = eF`: an
isomorphism of topological groups from the local matrix model `SplitBC.points b n F.Carrier`
onto the `K_v`-points of `splitBC K b n`. `finitePointsHomeomorph_mem_parabolic_iff`,
`finitePointsHomeomorph_mem_levi_iff` and `finitePointsHomeomorph_mem_unipotent_iff`
show that it matches the subgroups `P`, `M` and `N` of the local standard parabolic
`SplitBC.standardParabolic F c` (module `Langlands.Endoscopy.Classical.SplitBCJacquetCell`)
with the points of the standard parabolic, Levi and unipotent subgroup schemes. The
statement is made for an arbitrary `F` and `eF` because on the carrier of
`CompletionPadic.padicField v` instance search finds the completion topology rather than
the canonical one; `F = CompletionPadic.padicField v` with `eF = finiteCompletionEquiv v`
is an instance.

## Provenance

The module is internal: it specializes the isometry group scheme of
`Langlands.GroupScheme.FormIsometry` to the Gram matrices of the local matrix models and
transports matrices along ring isomorphisms. No literature theorem is invoked.
