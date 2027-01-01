# Detecting rational regularity in a completion

`torusCoordinateRegularity` proves `TorusCoordinateRegularityStatement`.
The proof starts with two tensor identities. Contraction on the second
factor commutes with applying an equivariant map to the first. Also,
`pairTensor` equals contraction followed by the identification with local
units. In both cases tensor induction reduces the calculation to linearity
with respect to multiplication by the character value on a lattice vector.

For `coordinates` on a principal image, the first identity moves contraction
through the principal embedding. The result is the tuple `localDiagonal` of
the contracted unit. For `readAt`, the additive identification with the
local group cancels its inverse in `tensorCharacter`. The two tensor
identities then move contraction through the projection and the principal
embedding. Cancelling the two directions of the local unit isomorphism
leaves the image of the same unit in the chosen completion.

Every field embedding induces an injection on unit groups and preserves
one. Thus each nontriviality test at the chosen place is equivalent to its
rational test, which also implies the test at each remaining place. Finally,
the component projections are continuous and the unit groups are Hausdorff.
The regular locus is a finite intersection of inverse images of complements
of singletons, hence open.
