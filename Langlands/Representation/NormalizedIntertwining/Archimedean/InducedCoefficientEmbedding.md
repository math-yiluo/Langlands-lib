# Coefficient embeddings in the scalar model of induction

The transfer of Levi slices applies a tensor product of block maps in the
compact picture and extends the resulting slices by parabolic covariance.
This realizes the coefficient-map step in induction in stages used in
Mœglin–Waldspurger (1989), §I.8, printed pp. 633–634.

`TransferData.transfer_injOn` chooses a linear left inverse on each block
space. Their tensor product recovers the source slices on the compact group.
The Iwasawa decomposition then recovers the whole source function.

`TransferData.inducedMap` restricts the transfer to a map of induced
`(𝔤, K)`-modules when a landing condition in the target induction is given.
The target vectors are `K`-finite because the transfer commutes with the
compact action. Equivariance for the Lie action follows from commutation
with right derivatives.

`TransferData.compactRestriction_inducedMap` evaluates the transferred
coarse slice on the image of the finer Levi. Multiplication by the ratio of
the coarse and fine inducing characters gives the finer chart. If this
ratio is independent of the outer twists, the same chart map applies at
every twist.
