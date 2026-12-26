# Target transfer tensors as tests on the auxiliary group

The target tests of a transfer setup `T` (`TransferSetup.target`) live on
the single local component `T.aux.localTarget v` of the auxiliary group
\(\tilde G'\) at each place, with index type `Unit`. The tests built from
the target levels on the auxiliary K-group itself,
`TargetLevels.tests T = T.targetLevels.tests T.targetCharacter`, use the
local component indices of `T.aux.H`, of which there is exactly one,
`T.aux.localIndex v` (`Auxiliary.localIndex_eq`). Since
`T.aux.localTarget v` is the component at `T.aux.localIndex v`, the two
families have the same component tests, central embeddings, characters and
levels at that index. This module identifies their tensors, so that the
statements of `RealizedTests` for tests built from levels apply to the
target.

`place` and `placeInv` compare the local tests at one place, `joint` and
`jointInv` the joint archimedean tests, and `block`, `blockInv` the tests
of one block. `block_blockInv` proves that `block` undoes `blockInv`.
`toLevels` and `ofLevels` are the induced maps of tensor products over the
blocks of \(V\) (`PiTensorProduct.map`); `toLevels_ofLevels` and
`toLevels_surjective` follow by comparing elementary tensors.

`pointEval_toLevels` proves that evaluation in the target coordinates
(`LocalLabels.target T`) at a point of the auxiliary group equals the
evaluation of `toLevels` of the tensor for the identity labels
(`LocalLabels.ofLevels`). On elementary tensors both sides are products
over the blocks, and each factor agrees once the component index is
replaced by `T.aux.localIndex v`. `geometric_toLevels` restates this on the
height domain of the auxiliary central torus `T.central.torus`.

Given `SmoothStatement` and `CompactSupportStatement` for the auxiliary
data `T.aux.H`, `T.central.torus`, `T.targetCharacter`, `T.targetLevels`,
the map `toHecke` sends target tensors to
`GeometricTests.hecke T.targetCharacter V harch hZ K`, with values given by
the target realization (`toHecke_apply`). `toHecke_surjective` proves its
surjectivity from `LiftStatement` for the same data.
