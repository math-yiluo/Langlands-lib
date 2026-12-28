# Pinned descent with integral stabilizer tori

The covering normalization of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§4.4 and 5.3, enters both the main
descent and the auxiliary terms of the comparison in §§5.4 and 6.3.
This module proves the strongly regular equality for a pinned expansion
under an additional good reduction hypothesis on one rational class per
twist. The hypothesis is imposed separately in each auxiliary transfer.

`PinnedStandardFamily.IntegralTori` selects an unrefined class, a
reduction of the covering product and `GoodTorusReduction` for the
ambient image of the largest compact subgroup of its stabilizer. The
upper and lower integral torus levels and the special fiber isogeny give
ratio one by `GoodTorusReduction.ratio`. `ClassChart.torusProduct_mass`
identifies that ratio with the class mass, and `Transfer.classRatio_eq`
transports it to the chosen reference class for the twist. Thus the mean
of the reciprocal ratios is one for a family with such data at every
twist. No comparison of the sizes of the twist sets is necessary.

`CompactRegular.PinnedExpansion.LocalComparison` contains the local Lie
models for the main diagram and every node of stable subtraction at a
common bound \(N\). Its `StandardSource` and `PairedSource` are the
respective local Lie equations at all the required arguments. Under
\(2<p\), `WaldspurgerGood N p` and weighted facet independence, `lie`
specializes these sources by `LocalModels.specialize`, including every
nonzero row and induced pair.

`identity_of_integral_tori` identifies the residue characteristic in the
extension valuation, applies this specialization, and uses the stable
comparison with all coefficients equal to one. It gives
\((P.\mathrm{sums}\ j).\mathrm{endoscopic} =
(P.\mathrm{sums}\ j).\mathrm{transferred}\) with the transfer convention
of `PinnedStableComparison`, including the corrected inverse. It assumes
the pinned expansion and the indicated models. No existence theorem for
these data at an arbitrary strongly regular argument is asserted.
