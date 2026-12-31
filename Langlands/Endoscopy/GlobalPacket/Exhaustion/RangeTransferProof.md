# Proof of counted comparison from transfer data

`rangeTransfer` first applies `properTransfer` at every proper parameter
and level, producing `ProperComparison`. Use the `CountedAssemblyStatement`
hypothesis with the discrete range hypothesis,
`blockModels`, `selectionTest` and `GlobalPacket.evenOrbit`. Its first
implication reduces the claim to transfer at the nonproper parameters.

For those parameters `residualSupport` empties the proper selection.
Use the empty selection alternative of `ellipticTransfer`. On the
admissible branch the stable comparison is supplied directly. On the
remaining branch the parameter is absent. Apply `absentTransfer` to
the empty copy type, the group and weight data and the matching rows
whose supports avoid the prescribed class. This gives the needed stable
comparison for each choice of measures.
