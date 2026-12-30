# Measured transfer at all infinite places

For the comparison of induction and transfer in Arthur, *A stable trace formula I*, §10, pp. 139–140, this module assembles the archimedean source and target calculations. The orbital weights and stable transfer sums follow §1, pp. 17–21 and §4, p. 64.

`MeasuredRow.JointConstantTerm` is the pointwise integral identity on the component tuple of each matching source. It allows one function of all the archimedean variables. `jointSource` applies `Parabolic.joint_normalized` to the local measured rows, with each discriminant ratio supplied by `scale_spec`. Thus the normalized source factor is the product of the calculated scales.

`jointPath` combines this identity and a joint local matching with `OverPoint.jointValues`. The latter supplies both the target reindexing of selected patterns and the target quotient integrals, using the specified components and a point of the global class. At each place the target change divides the test scalar by the positive weight of the reference point. Multiplying by that weight in `JointPath` gives back the prescribed scalar, so the product agrees with the scaling of the joint test on the tuple.

This construction uses the local orbit maps with parabolic and measure data, the factor relations on matching points, continuity of the ambient test, the joint constant term and matching, the measured choice over the reference point, agreement of the target Haar normalizations and the test on the chosen components, and inclusion of all infinite places. Comparison of the normalization products of two different paths is a further step.
