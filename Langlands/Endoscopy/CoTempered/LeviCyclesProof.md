# Producing a matched Levi test

`leviCycles` proves `LeviCyclesStatement` by constructing the matching
data used in `leviProduct`. It retains the full paired trace normalization
and the orbital formulas of `LeviCycles.Formula` as hypotheses.

For one cycle `transferOne` applies `cycleFactorTransfer` to the repeated
block test. This gives both equality of the orbital sums and the stable
value of the transferred test. The required cycle match belongs to the
generating set of the span, since pulling the repeated tensor through
the coordinate isomorphism and its inverse recovers that tensor.
`transferGL` chooses these transfers simultaneously. On both sides
`productSum_piTensor` converts the orbital sum into a product, so the
single-cycle equalities multiply. The stable tensor formula gives the
corresponding product of convolution traces.

The relation `Formula.joint` asks for a Schwartz–Bruhat representative
of a given function on the endoscopic product with equality of all
the specified orbital distributions. For a GL test times a sum of
residual tensors, `total` identifies the representative pointwise.
Extensionality then allows `normalize` to apply the prescribed full
trace identity to this representative. On the complementary orthogonal
component, `zero_match` uses dependence of every residual source
distribution on the prescribed component. The residual test vanishes
there, so the product formula and linearity give a match with zero.

The public theorem `LeviCycles.Formula.matched` takes a formula datum
`M : LeviCycles.Formula F U w s ε`, the signed lifts `R.SignedLifts p U`
and the involutivity of every twist `U.θ (p.gl j)`, and concludes
`Nonempty (LeviProduct.Matching F w s ε U)`. Its proof takes the
invariant tests supplied by `signedGLTest`. The labeling and parity of
the cycles identify the product of their single-block traces with the
nonzero signed trace. For a residual test on the prescribed component,
multiply the two orbital equalities pointwise before applying the common
linear map at each orbit. This constructs `LeviProduct.Matching` with the
same GL test for all residual tests. It uses neither the residual
hypotheses `D.ECR2 p.residual` and the label-to-pairing condition nor a
`ResidualComponent` representative, so the matching is available on its
own.

Finally, `leviCycles` applies `leviProduct` to the matching produced by
`matched`, which yields the desired product identity `F.ProductIdentity U w s`.
