# Comparing the two given local stable Lie families

`pairedAtTransfer` proves `PairedAtTransferStatement`.

`PairedPoint.eq_transport` clears the rational character pullback by the
product of the two lattice indices and identifies the second point of a
`PairedPoint` with the transported toral point. Cancellation is valid by the
unit conditions. `PairedAt.graph` deduces that each `PairedAt` lies on the
graph of the regular parameter map. `pairedMatching` gives the matching on the
other side and preservation of integrality.

On the integral locus, `StableLieFamily.standardize_stable_eq` first uses
`standardize` at every node of the two identical induction diagrams for a
given datum. The restrictions still have matching labels and meet the same
rank bound. Apply `compared_one` to the trivial characters to identify every
ordinary sum, and hence the two inputs to the same stable recursion. This
gives equality of the compact-normalized stable values.

Next `StableLieFamily.toralChart` pulls back each full-node chart along its
parameter restriction, and the identifications in `Uses` assemble the actual
recursion into `StableLieFamily.regularTower`. By `standard_scale`
(`regularTower_reduction`) its reduction value is its compact-normalized value
divided by the compact mass. That mass is identical in the two fields by
`compactRatio_eq_of_matches`, so `regularTower_eq` equates the two reduction
values. Inside each field the two supplied measures give `MatchedValues` with
the identity Weyl element, so `matchedValues_iff` expresses the two local
values as their reduction values divided by a common positive scalar
(`PairedPoint.normalization`). The quotient of the two scalars works for both
sides.

Off the integral locus all four values vanish by `stable_zero`. In both cases
cancelling the nonzero common scalar proves the equivalence for any complex
coefficient without dividing by either stable integral.
