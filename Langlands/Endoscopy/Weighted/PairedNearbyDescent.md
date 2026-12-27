# Descent from nearby product comparisons

This module combines the effective monodromy reduction, local constancy of positive rows, cancellation on the Levi interval and prime descent. Its conclusion `pairedLocalIdentity_of_nearby` is conditional on a comparison at sufficiently large unramified stages.

## The retained table and the auxiliary factors

`Table.positive` pairs the ordinary positive tables of the two normalized families. They use the transported frame and the paired system of Levi cuts on the second side. `Table.Compared` asks for a finite list of individually removable tables such that the convolution of the given table with their product matches on the whole Levi interval. A removable table satisfies the comparisons on that interval and has nonzero bottom mass. The list may be empty, in which case its product is the base table of mass one.

`Table.positiveStable_of_compared` uses `removable_productList` to combine the auxiliary factors. Then `Table.peels` cancels their product, and `Peels.stable` gives the full-group comparison. The top rows are exactly the original positive rows by `positiveTable_top` on each side.

## The order of the choices

Fix a pair of toral representatives and a depth $n$. The hypothesis `NearbyComparison` allows a residue threshold depending on these choices. At each unramified stage above that threshold whose degree is congruent to one modulo the group order, it is given a pair of compatible regular Cartan values over the residue field. For each pair of normalized upper families it asks for two regular parameters with representatives satisfying the respective `ToralMatch` conditions at depth $n$ and a comparison of their positive table as above. The criterion only needs the two individual matches and the comparison. A construction can impose additional compatibility on the new pair.

In `positiveStable_of_nearby`, choose a common multiple of the order of the acting group and the two periods of the rows. The stages of `UnramifiedStage.atIndex` for this multiple admit scalar rows on both sides. Their ordinary values satisfy prime descent, hence so do their stable values. For sufficiently large prime indices the residue cardinality exceeds both the required threshold and the number of roots of the first datum. `InfinityCartan.paired` supplies the regular values at infinity. The nearby comparison and cancellation give the equality for the new parameters. `ScalarRows.positiveRow_eq` identifies both rows with the scalar extensions of the original rows. Uniqueness in prime descent now gives the equality over the original field, including its coefficient.

Finally `pairedLocalIdentity_of_nearby` passes to a common effective quotient by `pairedLocalIdentity_of_effective`. The first family gives the required Levi directions. The eventual depth bounds for the two families hold simultaneously at some $n$, and their Levi jet bounds suffice to invoke the stated hypothesis. The reduction through the effective quotient also accounts for the original compatible choices of Haar measures.
