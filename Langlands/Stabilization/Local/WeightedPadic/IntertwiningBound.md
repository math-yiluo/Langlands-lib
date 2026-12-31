# A generic unitary inverse bound

For irreducible admissible unitarizable inducing data,
`StandardChart.irreducible_bound` gives a uniform lower bound in the
compact probability norms outside the zeros of a single nonzero regular
function on the unramified torus. It applies to the specified forward
`ContinuedPair`.

The proof follows the reduction to irreducible induced fibers in
`ActualCommonLeviUnitaryIrreducibilityProof` and
`ActualCommonLeviV3GenericData`. The given positive form provides
unitarizability directly. Pull back to the rational point group of the
parameter scheme, use generic irreducibility of unitary Levi induction,
and convert the polynomial witnessing this into a regular function. Do
this for each of the two parabolics.

For the reverse operator use a continuation for the contragredient,
which is unitarizable by the smooth dual equivalence. Multiply the two
irreducibility factors by the forward denominator and the inverse
parameter pullback of the reverse denominator. This product is nonzero
in the unramified regular function domain. At a unitary parameter off its
zero set, both inductions and the corresponding dual inductions are
irreducible. Nonvanishing of the standard operators gives bijectivity
there. These are the hypotheses of the compact norm estimate in
`ActualCommonLeviCompactNorm`, which supplies the uniform bound.
