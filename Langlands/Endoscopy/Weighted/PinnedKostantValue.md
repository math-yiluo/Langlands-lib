# The pinned Lie value at a Kostant origin

This internal calculation specializes `LieSplitting.KostantData.value` to `CoveringLevi.PinnedLieTarget`. It uses the root fields, the barred point and the splitting of the given matching.

`targetRoot` is the value of a symmetric root in the Lie product at the image of the barred point. It belongs to its root field by `DiagramTorusMatch.fields`. The Levi root comparison and regularity on the covering Levi imply `rootValue_ne_zero`. The splitting of the first Lie algebra then identifies this element with the scaled differential `lieValue` of the matched toral Lie point. The calculation uses `DiagramTransferRoots.lieValue_index` with the final central coordinate zero.

`RootDenominators` prescribes these elements as the denominators on the indices used by the Lie product. `atRootValues` constructs a target with that property by taking the scaled differential wherever it is nonzero and retaining the previous denominator elsewhere. This changes only the field `b` in the transfer root data. Any further compatibility with a group pinning must be checked for the chosen data.

For a transporter satisfying the split Kostant conditions, `kostant_value` first removes the inverse splitting term. With `RootDenominators` each remaining character is evaluated at one. Thus `kostant_one` gives value one for the original target with this choice, and `atRootValues_one` gives it for the constructed target. `kostant_factor` then reads the factor at any further transporter as the ordinary weight with the inverse parameter, using `PinnedOrdinaryWeight`.
