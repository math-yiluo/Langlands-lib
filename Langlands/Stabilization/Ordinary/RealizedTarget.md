# Target transfer tensors as tests on the auxiliary group

`TransferSetup.target` uses just the connected auxiliary group at its
designated local indices. `TargetLevels.tests T` uses all components of
`T.aux.H` with the prescribed levels and central character. The central
embeddings, characters and levels agree on the designated summand by the
definition of `TransferSetup.target`.

`place` includes the summand at `T.aux.localIndex v` and `joint` includes
the one at the tuple of such labels at infinity. Both use `LinearMap.single`
so all other entries vanish. `placeInv` and `jointInv` restrict to those
summands. `block` and `blockInv` combine the two cases. The tensor products
of these maps are `toLevels` and `ofLevels`. Restriction after inclusion
is the identity by `blockInv_block` and `ofLevels_toLevels`, first by
evaluation at the chosen labels and then on elementary tensors. Under
`Subsingleton T.aux.H.Index` every label is the designated one, giving
`block_blockInv`, `toLevels_ofLevels` and `toLevels_surjective` as well.

For any family `pointEval_toLevels` proves that inclusion after restriction
preserves the value at points on `T.aux.H.indices V T.aux.index`. On an
elementary tensor each evaluation reads exactly the summand retained by the
projection. `geometric` evaluates the included tensor on the height domain
via `LocalLabels.ofLevels`. `geometric_eq_zero` proves vanishing off the
designated tuple. By `LocalLabels.finiteIndex_eq` a different tuple must
differ at infinity, so the joint factor vanishes. Linearity extends both
identities to arbitrary tensors.

Given `SmoothStatement` and `CompactSupportStatement` for the auxiliary
data `T.aux.H`, `T.central.torus`, `T.targetCharacter`, `T.targetLevels`,
the map `toHecke` sends target tensors to
`GeometricTests.hecke T.targetCharacter V harch hZ K`, with values given by
the target realization (`toHecke_apply`). Under `LiftStatement`,
`mem_range_toHecke_iff` identifies the range with the tests supported on
the designated tuple. Restrict a full lift using `ofLevels`. The value
there is preserved and elsewhere both sides vanish. `toHecke_surjective`
gives surjectivity onto the full space in the singleton case.
