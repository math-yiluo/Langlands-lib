# The group schemes of two pinned dual groups in one matrix L-group

The module `Langlands.Endoscopy.Cover.PinnedDualGroupSchemeIso` compares two pinned dual groups
`D : PinnedDualGroup P b L` and `D' : PinnedDualGroup P b' L` (structure in
`Langlands.Endoscopy.Cover.PinnedDualGroup`) that sit in the same matrix L-group `L`. Their
bases `b` and `b'` of the split pairing `P` may differ. Each comes with a closed immersion
`rep : group ⟶ GL_n` of group schemes over `ℂ` whose complex points have matrices exactly
`L.dual` (the field `dual_eq`). The module builds an isomorphism of group schemes
`D'.group ≅ D.group` that commutes with the two closed immersions.

## Declarations

- `PinnedDualGroup.extPointIso`: over `ℂ`, the test object `SplitExistence.extPoint ℂ` used
  for points with values in the base field is isomorphic to `Over.mk (𝟙 (Spec ℂ))`, the object
  that defines `rationalPoints`.
- `PinnedDualGroup.rep_eq_of_matrix_eq`: if `D.matrix x = D'.matrix x'` for complex points `x`
  of `D.group` and `x'` of `D'.group`, then `x ≫ D.rep = x' ≫ D'.rep` as points of `GL_n`.
  `GeneralLinear.pointsEquiv` identifies `GL_n`-points over `Spec ℂ` with invertible
  matrices, and the global sections of `Spec ℂ` are identified with `ℂ`.
- `PinnedDualGroup.range_rep_le D D'`: the image subgroup functor of `D'.rep` lies in that of
  `D.rep`, on every test scheme. `D'.group` is smooth over `ℂ`, since its pinning makes it
  connected reductive, so its underlying scheme is reduced
  (`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`). For a
  reduced source and a closed subgroup target, `SplitExistence.range_le_of_extPoints` reduces
  the inclusion to points with values in `ℂ`. Those points of `D'.group` have matrices in
  `L.dual`, so they come from complex points of `D.group` with the same matrices, and
  `rep_eq_of_matrix_eq` turns this into equal points of `GL_n`.
- `PinnedDualGroup.groupIso D D' : D'.group ≅ D.group`: the two images are equal by
  `range_rep_le` in both directions, and `IsClosedSubgroup.sourceIsoOfRangeEq` gives the
  isomorphism of the sources of two closed subgroups with equal images.
- `PinnedDualGroup.groupIso_hom_comp_rep`: `(groupIso D D').hom ≫ D.rep = D'.rep`.
- `PinnedDualGroup.matrix_groupIso_hom`: for every complex point `h` of `D'.group`,
  `D.matrix (rationalPoints.map (groupIso D D').hom h) = D'.matrix h`. That is, on complex
  points the isomorphism is the identity of `L.dual` read through the two matrix
  descriptions.

## Mathematical role

A pinned dual group is a split reductive group over `ℂ` with a pinning, embedded in `GL_n` so
that its complex points form the connected kernel `L.dual` of the projection to `W`. Two such
structures on one `L` have the same complex points. Because both group schemes are reduced,
the module shows that they also have the same image in `GL_n` on every test scheme. The isomorphism
`groupIso` lets a pinning of `D'.group` be carried to `D.group`. Both pinnings then live on one
group scheme, and the conjugacy of pinnings of a split reductive group applies to them.
