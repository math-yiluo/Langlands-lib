# Barred faces with the transfer read in the full group

`ExponentialPosition.FullTransfer.BarredFaces` adapts the comparison of `PinnedBarredRows` to the proper Levi setting of `PinnedFullTransfer`. For each barred face it fixes a new ordinary origin, a geometric centralizer with its coroot lattice and labels evaluated at the inverse parameter. It requires the lift equality of `PinnedFullOrigin` only on faces with nonzero scalar.

`classes` first uses the quotient of rational Lie classes at the new origin. It then applies the common coroot lattice comparison of `PinnedOrdinaryIndex`. The evaluation rule for the labels identifies the barred coefficient with the ordinary weight, which `OrdinaryOrigin.factor` identifies with the combined coefficient. `comparison` thus expresses the weighted group summand at the original refined index as the factor at the corresponding barred class.

The comparison of quotient measures and vertices is separate. `Measured` asks for coordinates on the two rows for these same labels, for every system of measures allowed by the twist presentation. Given those coordinates, `identifies` combines them with the face scalars and factor comparison. `barred_groups` applies `TwistPresentation.groups` to all surviving twists. It retains the finite fibres of the original group sum.
