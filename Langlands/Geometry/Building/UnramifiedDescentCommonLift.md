# Lifting unramified descent into a common split apartment

The opening comparison in Kaletha and Prasad, *Bruhat–Tits Theory*, §7.11
relates a finite separable scalar extension to unramified fixed-locus
embeddings. `exists_unramifiedDescent_commonLift` constructs the lift of one
vertical arrow into a prescribed split apartment in a further Galois field.

Over the splitting field, the lift from the intermediate building uses a
pinning of the ambient group with the base-changed centralizer as its maximal
torus. Uniqueness of the split apartment class lets this
lift use the tower transport of the prescribed class. The descent chart
has the expected affine direction by composition of the torus factors.
Invariance on its restricted characters implies Galois fixedness of the
lifted chart over the original field. These identities and rational-point
equivariance give `IsGaloisScalarExtension` for the composite.
