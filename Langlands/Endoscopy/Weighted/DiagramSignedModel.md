# Specializing a signed Weyl model at a diagram

`DiagramTransferRoots.Placement.Logarithms.pair_eq` compares the pairing of
`fullPoint` and `fullParameter` with the reference value of a signed Weyl
model. This is a derived step for the torus term of Mœglin–Waldspurger
I.6.3(13). The reference value uses just the model, so any two diagrams
satisfying the hypotheses for that model give the same full pairing.

`Placement` specifies a Weyl twist acting on the restricted roots and on
scalars as in the diagram, with the positivity, isolation and restriction
hypotheses for selecting roots. It gives maps in opposite directions on
the original complexes and identities for root and coroot evaluations
on the retained rows. `geomTransport` and `dualTransport` identify the
selected coordinates with the common ones. `geomMap` and `dualMap` extend
the resulting maps to both successive enlargements.

`Logarithms` requires a logarithmic pairing for the diagram with surjective
exponential maps and a lift of `dualMap` adjoint to `geomMap` on periods.
This yields a `Model.Specialization`. The `Boundaries` equations only
involve the original cochain and point coordinates. They include the
geometric root product and both dual corrections. Given the stated cycle,
regularity, parity, sign and root value conditions, `represents` applies
`toCommon_boundary` and `fromCommon_boundary`. The common cycles from
`SignedModel` have unit auxiliary points, so the two boundary witnesses
extend by units. Finally `pair_eq` uses the full cycle laws and the pairing
comparison for a specialization. Existence of the original maps, logarithms
and projected boundary witnesses remains a hypothesis.
