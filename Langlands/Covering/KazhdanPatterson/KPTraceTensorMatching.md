# Matching central averages of restricted tensors

The predicate `KPTraceCoverData.TameOutside` records the hypotheses of
`scaledUnitMatch` that depend on the choice of exceptional set. Outside a
finite set of places the level must be tame. The linear and covering central
characters must be trivial on their respective central levels, and the two
factors must equal the corresponding units scaled by `kpTraceUnitScale`.
The covering scale uses the preimage of the integral level. The character
condition uses the lifted level itself.

`TameOutside.assemble` forgets the character conditions and uses
`TensorAverages.assemble` to verify the restricted tensor conditions given
`LocalTest` on the selected set and factorization of central averages.

`TameOutside.matched` starts with a factored pair for the local central
averages. It assumes compatible global central characters with the indicated
finite restrictions, tame unit transfer, matching at the selected finite
places, matching at infinity and exceptional vanishing at a finite place.
For each remaining finite place, it substitutes the two scaled units and
uses `scaledUnitMatch` with the local Haar measures. This gives every finite
match required in `kpTraceMatchedTests`. Thus the only use of unit transfer
in this argument is at the places outside the selected set.
