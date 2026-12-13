# Uniform bounds on the rank-two cover

`gaussUniformHolomorphy` adapts the proof in
`KPEisensteinUniformHolomorphyKFiniteReduction` to a single rank-two cover.
This lets the scalar step use `gaussScalarHolomorphy`, whose pairing
argument only needs the one simple reflection.

For a fixed compact-finite section, take the Fréchet continuation from the
cover theorem. Glue its scalar evaluations on a common parameter domain and
identify them with the given continuation there by uniqueness. The local
Fréchet denominators give bounds uniform on compact subsets of the group
and continuous, rationally invariant values at regular parameters. For
the product of shifted completed L-functions, scalar holomorphy supplies
pointwise bounds after normalization. For the inverse product at an
exceptional character the assumed residue limit gives those bounds.
In each case the division argument of `KPEisensteinUniformHolomorphyProof`
turns the pointwise bounds into local uniform holomorphy.

`gaussWhittakerContinuation` then applies the compact quotient integration
argument in `KPEisensteinWhittakerKFiniteUniformReduction` and the positive
limit of the shifted normalizing product. This yields the continuation
and the conditional Whittaker residue formula used in the comparison.
