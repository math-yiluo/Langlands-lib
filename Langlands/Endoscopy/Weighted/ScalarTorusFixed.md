# Frobenius on torus points over an unramified stage

For a finite unramified Galois stage $K/F$ of degree $n$ and an affine
commutative group $T$ over $F$ with affine scalar extension,
`TorusFixedPoints.ofStage` supplies the fixed-point data of
`TorusOrderDescent`. Extension of rational points is a closed embedding,
its image is the fixed set of Frobenius on $T_K(K)$, and the $n$th iterate
of that continuous endomorphism is the identity. These data apply in
particular to the tori used to parametrize stabilizers in ordinary rows.

The proof of `closed_embedding` uses the module topology on $K$. An
$F$-linear retraction of the field inclusion is continuous, so the
inclusion is a closed embedding. The corresponding result for affine
rational points follows from `RegularSlice.closed_extend`. The Frobenius
automorphism is continuous by the same module topology. The identification
of rational points after base change with affine points with coefficients
in $K$ transports this continuity to the group action.

Iterating the action amounts to acting by the corresponding power of
Frobenius. The group order is $n$, and each automorphism is a nonnegative
power of Frobenius. Thus the $n$th iterate is the identity and any fixed
point is invariant under every automorphism. Galois descent of rational
points gives the asserted image, with the converse by functoriality of
extension on coefficients.
