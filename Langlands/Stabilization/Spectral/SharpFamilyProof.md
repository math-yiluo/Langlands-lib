# Summing the individual sharp character identities

`sharpFamily` proves `SharpFamilyStatement`, the finite family calculation
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1(7)–(8), pp. 1242–1243.

For each datum `adelicTransferRealization` gives semi-finiteness of the
transferred rows. Apply `adelicLevelSum` to these rows with the global
coefficients. The pure representative is a unit outside the level by
`Decomposed.isUnitOff`. Hence the trace at the given infinitesimal character
is the weighted sum of the individual traces over \(E(V)\). The comparisons
in `Sharp.Family` identify precisely these terms with the forms on the tensor.

`sharpEndoscopic` gives selection by the global character separately for
each index. For (7), enlarge the index set from \(E(V)\) to \(E(U)\) first.
Each extra index has a ramified place outside \(V\), so its original term
and therefore its projected term are zero. Now use insertion for each
individual index on this common finite set. For (8), `sharpLevels` gives
finiteness of \(C(V)\). Commute the two finite sums, factor out the global
coefficients, and sum the individual character decompositions.
