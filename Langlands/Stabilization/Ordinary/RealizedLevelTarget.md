# Target tensors at the levels of a central datum of the auxiliary group

For a transfer setup `T`, the target tests `T.target` live on the auxiliary
group `T.aux.H`, which has its own central torus `T.central.torus`, character
`T.targetCharacter` and levels `T.targetLevels`. The module
`RealizedTarget` includes target tensors into the tests built from the
target levels by zero extension (`TargetLevels.toLevels`). This module
carries the level realizations of `RealizedLevels` over to target tensors
for a central datum `A` on the component `i = T.aux.index` with
`Matches T.central.torus T.targetCharacter i A`. In particular the measure
`A.dz` used for target projection is compatible with a Haar measure on the
auxiliary norm-one group and a measure on its quotient by the central
kernel. The source measures play no role in this condition.

- `good_iff`: a finite place is good (`PlaceTests.Good`) for the target tests
  exactly when it is good for the tests built from the target levels. The
  finite index is unique by `LocalLabels.finiteIndex_eq`, so both conditions
  concern the same component, level, central embedding and character.
- `block_unit`: at a good place, the comparison of blocks carries the target
  unit test to the unit test of the tests built from the levels. Both unit
  tests are defined by the same formula on the same component.
- `toLevels_transition`: if every added place is good, tensor extension by the
  units commutes with `TargetLevels.toLevels`. On an elementary tensor, the
  factors at the old blocks are compared by `block`, and the factors at the
  added blocks are units, compared by `block_unit`. The joint archimedean
  block is never added.
The remaining results assume `FitsStatement` for `T.aux.H` with
`T.central.torus`, `T.targetCharacter` and `T.targetLevels`. For the designated
component `i` and a central datum `A` on it, they also assume
`Matches T.central.torus T.targetCharacter i A` and
`ArchFits (coordinates T.targetLevels T.targetCharacter) i A`.
Each level at which we use `realize` contains all infinite places.

- `realize T hF hA hK L harch` realizes target tensors in `L.space`
  by composing `RealizedLevels.realize` with `TargetLevels.toLevels`.
  `realize_apply` gives its values, and `range_realize` proves that its range
  is that of `RealizedLevels.realize` on this component. Indeed,
  `realize_ofLevels` shows that restricting a family tensor preserves its
  realization here by `level_eq_pointEval` and `pointEval_toLevels`.
- `lift_transition` assumes `EnlargementStatement` for the auxiliary data,
  `L.V ⊆ M.V`, `OutsideFits` for both levels and `T.target.Good` at each
  added finite place. Extending target tensors by the target units commutes with the
  common section `L.lift`. This is the target counterpart of the source
  hypothesis of `ProjectedTransfer.Levels.enlarges_of_lift`.
- `covers_finite` assumes `CoverageStatement` for the auxiliary data.
  Let `E` be a finite set containing all infinite places. Assume that for
  every finite `V ⊇ E` there exists an auxiliary level `M : A.Level` with
  `M.V = V` and `OutsideFits (coordinates T.targetLevels T.targetCharacter) i M`.
  Then the central projections of finitely many norm-one Hecke tests on the
  auxiliary component are adelic extensions of realized target tensors at
  one common level `L` with `E ⊆ L.V` and `OutsideFits`.
  The proof combines `RealizedLevels.covers_finite` with
  `range_realize`.
