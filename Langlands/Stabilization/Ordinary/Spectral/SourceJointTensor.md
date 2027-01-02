# Measured joint maps for the realized transfer tensor

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 71–73, treats products with a stable vanishing condition in the proof
of Corollary 5.2(b). The following derived comparison connects the product
used for tensor coverage in `SourceTensor` to the measured orbital rows
used in `SourceJointProducts`. The group, central character and level are
the same on both sides.

For a family `e` of finite linear maps, `finiteValue` evaluates the
transfer test on the indicated component. `MapsInto` requires this
function to lie in the range of the measured test embedding at each
finite place. `MapsInto.joint` chooses a preimage at each place. The
equation `MapsInto.finite` holds by that choice. The joint infinite test
is evaluated directly at the tuple of components and points, using that
the level contains every infinite place.

`MapsInto.function` identifies the resulting product on the **whole**
group of points with the realization of `e.tensor`. Indeed,
`LocalLabels.pointEval_tprod` evaluates the elementary tensor by a product
over blocks. Reindex by `blockEquiv` and split off `none`. That factor is
the joint infinite value by definition. The remaining factors agree by
`MapsInto.finite` after reindexing by `finiteSlots`.

Given the coordinate fit at the level, `MapsInto.realizes` restricts
this equality to each component of the height domain. It uses
`RealizedLevels.geometric_atLevel` and `DiscreteDomain.geometric_apply`
to obtain exactly the test `e.product h`. Membership of the unrestricted
realizations in `fullSpace` is an additional hypothesis, including almost
compactness and integrability of the orbital pullbacks.

Finally `MapsInto.comparison` assumes a Haar family compatible with the
regular normalization and detecting samples with measured comparisons
for `finiteValue` at each finite place. Substitution of `MapsInto.finite`
gives `JointMaps.Matches`, hence `JointComparison` for the discrete
product. This proves the product identification needed in the stable span
criterion of `SourceJointSpans` under the stated local and analytic inputs.
