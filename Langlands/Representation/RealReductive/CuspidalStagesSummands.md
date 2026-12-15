# Tempered summands of the intermediate induction

For a group of connected real points in the sense of `IsConnectedRealPoints`,
`CuspidalInductionStages.nonempty_summands` constructs a witness of
`CuspidalInductionSummands` for any given stages of induction from a Vogan
cuspidal representation. The construction uses the finite orthogonal
decomposition in `TemperedInductionDecompositionProof` on the full outer Levi.

The inner pair and the original pair have the same split subspace. The map
`leviCoefficientEquiv` therefore identifies their zero Levis by the underlying
elements of the ambient group. The resulting pullback of the original
coefficient is irreducible discrete series by transport along the unchanged
linear realization. In particular it is tempered. The outer Levi has connected
real points by `langlandsDecomposition`, and the inner exponent is imaginary,
so the tempered decomposition theorem applies. An isometry in the stage data
intertwines this pullback with the prescribed coefficient. Its induced isometry
transports the embeddings and their orthogonality. For the spanning assertion,
write the inverse image of an arbitrary vector as a finite sum and apply the
isometry to that sum.

Finally `innerInduction_split` identifies the outer split exponential with the
exponential of a central split Lie algebra element of the full Levi. By
`InducedSplitCentralAction` its action is the exponential of the inner exponent
on that element. This is one by the restriction on the inner exponent.
Injectivity of each intertwining isometry gives trivial action on its source.
