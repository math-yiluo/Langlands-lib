# The quasi-split even orthogonal groups over a field as group schemes

This module realizes the quasi-split special orthogonal group `SO_{2m+2}` and the full
orthogonal group `O_{2m+2}` of discriminant `d` over a field `K` with `2 ≠ 0` as group
schemes over `Spec K`, and ties their points over the completions of a number field to the
Library's local matrix models `EvenOrthogonal.MatrixModel.points m d` (module
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`) and
`ClassicalTits.Even.fullPoints m d` (module `Langlands.Endoscopy.Classical.TitsEvenFull`),
together with the standard parabolic, Levi and unipotent subgroups of the flags without wing.
These are the quasi-split groups `G = SO(2n)` (here `n = m + 1`) of J. Arthur, *The
endoscopic classification of representations: orthogonal and symplectic groups* (AMS
Colloquium Publications 61, 2013), §1.2, in the matrix realization of the local models: the
Gram matrix `EvenOrthogonal.MatrixModel.gramUnit m d` has entries `1` at `(x, 2m+1-x)` off
the binary plane and the diagonal entries `2` and `-2d` on it, so the group is split exactly
when `d` is a square.

## Transport of isometry conditions

`map_mem_formIsometry_iff φ hJ sl g` is the general statement behind the matching of points:
for a field `L`, a commutative `K`-algebra `A`, a ring isomorphism `φ : L ≃+* A` and Gram
matrices `J` over `K` and `J'` over `L` with the same image in `A`, the entrywise image of
`g ∈ GL_n(L)` lies in `FormIsometry.subgroup J sl A` (module
`Langlands.GroupScheme.FormIsometry`) exactly when `gᵀ J' g = J'` and, if `sl` holds,
`det g = 1`.

## The group schemes

- `gram K m d` is the matrix of `EvenOrthogonal.MatrixModel.gramUnit m d` over `K`.
- `groupScheme K m d sl` is `FormIsometry.groupScheme (gram K m d) sl`, the isometry group
  scheme of `gram K m d`, cut by the determinant when `sl` holds. `evenSO K m d` is the case
  `sl = True` (the quasi-split `SO_{2m+2}`) and `evenO K m d` the case `sl = False` (the full
  orthogonal group `O_{2m+2}`).
- `gram_map_eq f g hd`: the Gram matrix has entries `0`, `1`, `2` and `-2d`, so its images
  under ring maps `f : K →+* S` and `g : L →+* S` agree when `g d' = f d`.
- `mem_points_iff` and `mem_fullPoints_iff` unfold membership in
  `EvenOrthogonal.MatrixModel.points m d'` and `ClassicalTits.Even.fullPoints m d'` to the
  matrix conditions `gᵀ J g = J` and (for `SO_{2m+2}`) `det g = 1`.
- `map_mem_subgroup_iff_points φ hd g` and `map_mem_subgroup_iff_fullPoints φ hd g`: for a
  ring isomorphism `φ : L ≃+* A` onto a `K`-algebra and `d' ∈ Lˣ` with
  `φ d' = algebraMap K A d`, the entrywise image of `g` is a point of `evenSO K m d`
  (respectively `evenO K m d`) over `A` exactly when `g` lies in the matrix model of
  discriminant `d'` over `L`.
- `subgroup_eq_points K m d L` and `subgroup_eq_fullPoints K m d L`: for a field extension
  `L` of `K`, the points of `evenSO K m d` and `evenO K m d` over `L` are exactly the matrix
  models of discriminant the image of `d` in `L`.

## Standard parabolic subgroup schemes of flags without wing

A standard flag `EvenOrthogonal.StandardFlag m d` consists of cuts `c : EvenOrthogonal.Cuts m`
and an optional wing, a square root of `d`. For a flag without wing, the local standard
parabolic is block upper triangular in the coordinates of the matrix model, for the labels
`SplitBC.cutLabel .sp c.widen`. `standardParabolic K m d sl c`, `standardLevi K m d sl c`
and `standardUnipotent K m d sl c` are the subgroup schemes `FormIsometry.parabolic`,
`FormIsometry.levi` and `FormIsometry.unipotent` of `groupScheme K m d sl` for the weight
`ClassicalMatrixModel.cutWeight .sp (m + 1) c.widen = -SplitBC.cutLabel .sp c.widen`, with
the closed inclusions `standardParabolicHom` (into `groupScheme K m d sl`), `standardLeviHom`
and `standardUnipotentHom` (into the parabolic).

`mem_range_parabolic_iff φ y h hy`, `mem_range_levi_iff` and `mem_range_unipotent_iff`: for
a commutative `K`-algebra `A`, a ring isomorphism `φ : L ≃+* A` from a commutative ring `L`,
and a point `y` over `A` whose matrix is the entrywise image of `h ∈ GL_{2m+2}(L)`, `y` lies
in the image of the points of `standardParabolic`, `standardLevi` or `standardUnipotent`
exactly when `h` lies in `(shape (SplitBC.cutLabel .sp c.widen)).parabolic L`,
`.leviSubgroup L` or `.unipotentSubgroup L`. The proofs combine
`FormIsometry.mem_range_parabolicHom_iff` (and its Levi and unipotent versions) with the
transport lemmas `glRingEquiv_mem_blockParabolicSubgroup_iff` (and its versions) and the
descriptions `SelfDualBlocks.mem_parabolic_iff`, `mem_leviSubgroup_iff` and
`mem_unipotentSubgroup_iff` of the block shape subgroups for the monotone labels.

On the side of the local models, `stableFlag_none`, `basis_none` and `cells_none` record
that a flag without wing is its own stable flag, with trivial conjugating basis and cells
`c.widen`. Hence `mem_fullP_iff`, `mem_fullM_iff` and `mem_fullN_iff`: membership in
`ClassicalTits.Even.fullP`, `fullM` and `fullN` of the flag `⟨c, none⟩` is membership of the
matrix in the block parabolic, Levi and unipotent subgroups of the labels of `c.widen`.

The comparison lemmas take `⟨c, none⟩`. For a wing with `c.last < m` the local
block description uses `EvenOrthogonal.MatrixModel.wingBasis` and `c.finish`.
When `c.last = m`, `stableFlag` erases the wing in `fullP`, `fullM` and `fullN`,
and erasing it also leaves the connected parabolic over a p-adic field unchanged
(`Langlands.Endoscopy.Classical.EvenOrthogonalIdentityComparison`). When `d`
is nonsquare in `L`, every standard flag of the local model over `L` has no wing.

## Points over the completions of a number field

Let `K` be a number field and `i : Place K`, with completion `placeCompletion K i`. For a
topological field `L` with `2 ≠ 0`, a ring isomorphism `φ : L ≃+* placeCompletion K i` that
is continuous with continuous inverse, and `d' ∈ Lˣ` with `φ d' = algebraMap K _ d`:

- `soPointsHomeomorph i φ hφ hφ' hd` is an isomorphism of topological groups from
  `EvenOrthogonal.MatrixModel.points m d'` onto `PlaceGroupPoints K (evenSO K m d) i`
  (module `Langlands.Global.AdelicGroupLocalPoints`), and `oPointsHomeomorph i φ hφ hφ' hd`
  one from `ClassicalTits.Even.fullPoints m d'` onto `PlaceGroupPoints K (evenO K m d) i`.
  Each restricts the entrywise isomorphism `ClassicalMatrixModel.glEquiv i φ hφ hφ'` to the
  matrix model and the isometry subgroup (by `map_mem_subgroup_iff_points` or
  `map_mem_subgroup_iff_fullPoints`) and composes with the inverse of
  `FormIsometry.affinePointsHomeomorph`.
- `affinePointsEquiv_soPointsHomeomorph` and `affinePointsEquiv_oPointsHomeomorph`: the
  matrix of the image of `g` is the entrywise image of `g` under `φ`.
- `soPointsHomeomorph_mem_parabolic_iff`, `soPointsHomeomorph_mem_levi_iff`,
  `soPointsHomeomorph_mem_unipotent_iff` and the three `oPointsHomeomorph` versions: the
  image of `g` lies in the image of the points of the standard parabolic, Levi or unipotent
  subgroup scheme of the cuts `c` exactly when the matrix of `g` lies in the corresponding
  block subgroup of the labels of `c.widen`.

## Finite places

For a finite place `v`, a `p`-adic field `F` (with its canonical topology, the scoped
instance of `Langlands.PadicField.CanonicalLocalField`), a ring isomorphism
`eF : F.Carrier ≃+* placeCompletion K (.inr v)` continuous in both directions, and
`d' ∈ F.Carrierˣ` with `eF d' = algebraMap K _ d`:

- `soPointsHomeomorph_mem_standardParabolic_iff`, `soPointsHomeomorph_mem_standardLevi_iff`
  and `soPointsHomeomorph_mem_standardUnipotent_iff`: `soPointsHomeomorph (.inr v) eF heF
  heF' hd` matches the subgroups `P`, `M` and `N` of the local standard parabolic
  `EvenOrthogonal.MatrixModel.standardParabolic F ⟨c, none⟩` (module
  `Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell`) with the points of the standard
  parabolic, Levi and unipotent subgroup schemes of `evenSO K m d`.
- `oPointsHomeomorph_mem_fullP_iff`, `oPointsHomeomorph_mem_fullM_iff` and
  `oPointsHomeomorph_mem_fullN_iff`: `oPointsHomeomorph (.inr v) eF heF heF' hd` matches
  `ClassicalTits.Even.fullP`, `fullM` and `fullN` of `⟨c, none⟩` with the points of the
  standard parabolic, Levi and unipotent subgroup schemes of `evenO K m d`.

As in `Langlands.Global.ClassicalMatrixModel`, the statements are made for an arbitrary `F`
and `eF`; `F = CompletionPadic.padicField v` with
`eF = ClassicalMatrixModel.finiteCompletionEquiv v` is an instance.

## Provenance

The module is internal: it specializes the isometry group scheme of
`Langlands.GroupScheme.FormIsometry` to the Gram matrix of the local matrix models of the
even orthogonal groups and transports matrices along ring isomorphisms. No literature
theorem is invoked.
