# The isometry group scheme of a Gram matrix

This module builds, for a commutative ring `R`, a finite index type `n`, a matrix
`J : Matrix n n R` and a decidable proposition `sl`, the closed subgroup scheme of
`GL_n` over `Spec R` whose points over an `R`-algebra `A` are the invertible matrices
`g` with `gᵀ J g = J`, and with `det g = 1` when `sl` holds. Over a field of
characteristic zero, a nondegenerate symmetric form gives the orthogonal group
or, with the determinant cut, the special orthogonal group. A nondegenerate
alternating form gives the symplectic group. These are the classical examples
in J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §1.2. The module also cuts out intersections with the block
subgroups of `GL_n` for a weight function `e : n → ℤ`.

The group scheme is defined by the equations above. The module proves nothing about
smoothness, connectedness or reductivity; it uses no hypothesis on `J` (it need not be
invertible or symmetric).

## Cut subgroup schemes

Everything is built with the cut construction `Corepresented.cutGroupScheme` of the
module `Langlands.GroupScheme.CorepresentedClosedSubgroup`: a family of subgroups `H A`
of a corepresented group functor that is cut out by an ideal `I` of the corepresenting
algebra gives the closed subgroup scheme `Spec (B ⧸ I)` with closed immersion
`Corepresented.cutHom`. Three general facts are added in the namespace
`Langlands.GroupScheme.Corepresented`:

- `IsCutOutBy.restrict`: if `H` is cut out by `I` and `H'` by `I'`, then inside the cut
  group scheme of `H` the subgroups `H' A ∩ H A` (as `(H' A).comap (H A).subtype`) are
  cut out by the image of `I'` in `B ⧸ I`. This allows nested cuts.
- `affinePointsEquiv_cutHom`: on affine points, composing with `cutHom` is the
  inclusion of `H A` into the points of the ambient group.
- `mem_range_cutHom_iff`: an affine point of the ambient group scheme lies in the image
  of the cut group scheme exactly when the corresponding point lies in `H A`.

## The isometry group scheme

- `subgroup J sl A` is the subgroup of `GL n A` of the isometries of the form with
  Gram matrix `J.map (algebraMap R A)`: the `UnitaryGroup.ofForm` subgroup for the
  identity involution of `A`, intersected with the kernel of the determinant when `sl`
  holds. `mem_subgroup_iff` unfolds membership to the two matrix conditions.
- `universalMatrix n R` is the matrix of coordinate functions in the coordinate ring
  of `GL_n`, and `universalMatrix_map_classify` says that the classifying algebra map
  of `g : GL n S` sends it to `g`.
- `relations J sl` is the set of entries of `Xᵀ J X - J` for the universal matrix `X`,
  together with `det X - 1` when `sl` holds; `ideal J sl` is the ideal they generate.
  `classify_eq_zero_iff` proves that the classifying map of `g` kills this ideal
  exactly when `g ∈ subgroup J sl S`, which is `isCutOutBy`.
- `groupScheme J sl` is the resulting group scheme over `Spec R`, `inclusion J sl` its
  closed inclusion into `GeneralLinear.groupScheme n R`. It is affine
  (`isAffine_groupScheme`) and the inclusion is a closed subgroup
  (`isClosedSubgroup_inclusion`).
- `affinePointsEquiv J sl A` is the group isomorphism from the points over an
  `R`-algebra `A` onto `subgroup J sl A`; `affinePointsEquiv_inclusion` says that the
  inclusion into `GL_n` becomes the inclusion of matrices.
- For a topological `R`-algebra `A` that is a topological ring,
  `affinePointsHomeomorph J sl A` upgrades `affinePointsEquiv J sl A` to an isomorphism
  of topological groups, for the point topology of the group scheme and the subspace
  topology of `subgroup J sl A` in `GL n A`. The proof uses that the inclusion is a
  closed immersion, so that the map on points is an embedding
  (`isEmbedding_affinePointsTarget`), together with the published homeomorphism
  `GeneralLinear.affinePointsHomeomorph` for `GL_n`.

## Intersections with block subgroups

The names `parabolic`, `levi` and `unipotent` refer to the ambient general
linear group. Their intrinsic interpretation in the isometry group requires
compatible weights and form, as for the self-dual cuts in the characteristic-zero
split symplectic and odd orthogonal models. For arbitrary weights the last
intersection need not be the unipotent radical of the first.

For weights `e : n → ℤ`, with the block subgroups `blockParabolicSubgroup`,
`blockLeviSubgroup` and `blockUnipotentSubgroup` of `GL_n` from
`Langlands.GroupScheme.Dynamic.GeneralLinear` (the invertible matrices with
`g i j = 0` for `e i < e j`, with `g i j = 0` for `e i ≠ e j`, and with `g i j = δ i j`
for `e i ≤ e j`):

- `parabolicFamily J sl e A` is the intersection of `subgroup J sl A` with the block
  parabolic subgroup; `isCutOutBy_parabolic` cuts it out of the isometry group scheme
  by restricting the cut of the block parabolic of `GL_n`. This gives
  `parabolic J sl e` and the closed inclusion `parabolicHom J sl e` into
  `groupScheme J sl`.
- `leviFamily` and `unipotentFamily` are the intersections with the block Levi and
  block unipotent subgroups, viewed inside `parabolicFamily`; `isCutOutBy_levi` and
  `isCutOutBy_unipotent` cut them out of the parabolic, giving `levi J sl e`,
  `unipotent J sl e` and the closed inclusions `leviHom` and `unipotentHom` into
  `parabolic J sl e`.
- `parabolicPointsEquiv`, `leviPointsEquiv` and `unipotentPointsEquiv` identify their
  points over `A` with these subgroup families, and `affinePointsEquiv_parabolicHom`,
  `parabolicPointsEquiv_leviHom` and `parabolicPointsEquiv_unipotentHom` say that the
  inclusions become inclusions of matrices.
- `mem_range_parabolicHom_iff`, `mem_range_leviHom_iff` and `mem_range_unipotentHom_iff`
  describe the images of the points: a point comes from the subgroup scheme exactly
  when its matrix lies in the corresponding block subgroup of `GL n A`.
  `mem_range_levi_iff` and `mem_range_unipotent_iff` give the same description for the
  composite inclusions of the Levi and unipotent subgroup schemes into
  `groupScheme J sl`.

## Provenance

The module is internal. It assembles the published cut construction for corepresented
group functors, the coordinate ring of `GL_n` and the block subgroups of `GL_n`. No
literature theorem is invoked.
