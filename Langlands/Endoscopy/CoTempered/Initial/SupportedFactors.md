# Recovering both parameters on the support of induction

`InitialOnSupport.factors` constructs the local factor data for
[`InitialBranchOnSupportStatement`](../InitialBranchOnSupport.md).
It compares the ordinary and Arthur parameters on the same Weil
representatives as in AGIKMS, Lemma 7.2.2(2) and §7.3, pp. 123 and 126–127.

## Identifying the Weil classes

The [supported recovery calculation](SupportedSign.md) gives the standard
segments and residual parameter. Applying `standardTwists_initial` gives
all twists, including reflected segments. Each twist has positive length
and its Weil class occurs in the inducing parameter. An unaltered block
already occurs there, and a shifted pair has a source at length one.

`trace_of_label` chooses an original block in that class. The singleton
Weil constituents and `initialWeilMatch` supply inverse intertwining
matrices. Cyclicity of trace and triviality of the original Deligne action
then give equality of Weil traces. Using this for both residual and segment
labels, `ordinaryRowOfLabels` constructs the coordinates `Ordinary` on
`InitialOperators`. This choice of operators lets the argument use
`Lines` without the unrestricted rank-one splitting field of
`InitialTableInputs`.

## From traces to shapes

`Ordinary.shape` carries out the [ordinary trace calculation](Ordinary.md).
The presentation gives the tempered trace after identifying the residual
key and removing the empty bad part. Summing the matrix entries over the
two tensor indices gives each positive segment trace. `reflectedTerm`
and `blockDual` give the reflected terms with the opposite twists. Their
sum with the tempered trace is the character of the ordinary parameter.
Positivity of all lengths permits `shapeOfTrace` to give the decomposition.

`basesArthurShape` supplies the Arthur side. `factorsOfShape` combines
the two shapes with the marked GL shape. The underlying Weil
representatives have trivial Deligne action. The given bases and marked
representation provide the temperedness, duality and irreducibility
properties. `initialWeilMatch` finally identifies the original blocks
isomorphic on the Weil group to the marked representation exactly by
equality with its label.
