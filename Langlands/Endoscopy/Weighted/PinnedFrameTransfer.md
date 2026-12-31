# Transfer on an integral frame

`PinnedArgument.IntegralFrame.TransferAt` couples an algebraic covering square to the local transfer data on its derived exponential position. `twists` uses all surviving indices of one integral frame and the same set of smaller Levi classes at every index. It retains the original pinned argument's positive ambient measures, divided row and pinned Levi. In particular, the normalization used in the local comparison is fixed before choosing the squares.

The two uses of the construction correspond to the descent of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.4–5.7.

* `InertialTransfers` asks for the local data together with a Jordan pinning, an unramified source torus and neutral roots only at a hit with no integral position. Since such a hit gives an integral frame, `InertialTransfers.frameTransfers` can use its squares to construct the compatible charts. The required reference regularity follows from the covering descent. This allows the exclusion argument of `PinnedHitTransfer` under its torsion coordinate hypothesis.
* `IntegralFrame.Calibrated` uses a matching descent for the same Jordan decomposition and hyperspecial lifts. It also requires the Kostant face data and standard charts of `PinnedKostantFaces` at each surviving twist. The single matching determines the hyperspecial row for all faces. `Calibrated.hyperspecial` builds the comparison and `Calibrated.transferred` gives the transferred sum as the ordinary Lie expression multiplied by the mean of the inverse twist ratios divided by the ambient volume.

Both constructions are conditional on the specified local geometric data. Existence of a match with integral torsion alone does not supply a transfer chart, a calibration or a hit on the unit.
