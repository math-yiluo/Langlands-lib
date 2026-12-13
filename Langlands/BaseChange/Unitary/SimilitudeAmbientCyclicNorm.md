# The two norm equations of an ambient lift

Over a commutative test algebra $R$, the product of the iterates of the
cyclic generator on $(L\otimes_k R)^\times$ is the image of the determinant
norm. This follows by interchanging the tensor factors in the product
formula of `SimilitudeCyclicTensorHilbert90`.

For the ambient group of the norm resolution, `ambientExchange` cancels
$K$ and puts $L$ first, identifying its two upper factors with units of
$L\otimes_k(P\otimes_k R)$ and $L\otimes_k R$. Both the inclusion and
the action are compatible with this change. Applying the product formula
to the two projections and cancelling the injective scalar inclusions gives
`isAmbientCyclicNorm_iff`. It expresses the prescribed cyclic product as
two determinant norm equations over $P\otimes_k R$ and $R$ respectively.
