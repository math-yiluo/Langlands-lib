# Nonvanishing twisted trace for commuting actions

`JointlyIrreducible` says that the only closed subspaces invariant under all
actions in a finite sequence are zero and the entire space. Suppose the
actions are pairwise commuting and unitary, and that each test operator
$X_i$ commutes with the actions at all other indices. Assume $Y\ne 0$ and
a `TwistedOccurrence` for each action with its own $X_i$ and the common
$Y$. Then `JointlyIrreducible.trace_ne` proves that
$X_0\cdots X_{k-1}Y$ is trace class and has nonzero trace.

## Origin and proof

This result combines the multiplicity-space and Hilbert tensor trace lemmas
by induction. With no actions every closed subspace is invariant. The
nonzero operator ensures a unit vector exists, and its span is the entire
space. Computing in that one-vector basis gives the nonzero trace.

For the first action, the closed span of the images of its local
intertwiners is invariant under all the others by commutation. It is
nonzero by occurrence, hence total. `IsotypicProduct.exists_product` now
realizes the space as a tensor product. A closed invariant subspace of
the multiplicity factor gives a closed invariant subspace upstairs by
spanning the corresponding pure tensors and taking the closure. Applying
the adjoint of evaluation at a unit vector recovers the original subspace,
so the remaining actions are jointly irreducible.

The twist factors into a local unitary and a nonzero residual operator.
`IsotypicProduct.occurrence` supplies the remaining local data after
compression, so induction applies. On pure tensors the ordered product
followed by $Y$ acts by the first local trace-class test and the compressed
twisted product. `HilbertProduct.traceClass` and `HilbertProduct.trace`
therefore give trace class and a product of two nonzero traces.
