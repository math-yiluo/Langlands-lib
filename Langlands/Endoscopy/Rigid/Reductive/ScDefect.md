# Central two-cocycles in a simply connected derived group

`exists_sc_defect` realizes a locally constant two-cocycle with values in
the scheme-theoretic center of a simply connected derived group $D$ as
$n_\sigma\sigma(n_\tau)n_{\sigma\tau}^{-1}$, where $n$ is a locally
constant cochain in $D(K)$. The base field and separable closure are as
in `IsLocalInvariant`. This provides the correction for a central lift of a
cocenter cochain in the construction of the reductive invariant.

First work with a simply connected cover in an
`AlgebraicFundamentalGroup.Choice`. Use `LocalDuality.scTorusRootDatum` for
the absolute root datum of the preimage torus, the Galois action and the
absence of common nonzero zeros of all roots. Simple connectivity survives
field extension, so `splitSimplyConnectedCorootSpan` gives the integral
spanning property for the coroots. The cocharacters of the split torus
are free. Thus `exists_twist_splits` supplies the Weyl twist required by
[the normalizer construction](CentralDefect.md).

For the given derived group the identity is itself a simply connected
cover, by the universal property of central isogenies onto a simply
connected group. Choose any maximal torus in the ambient reductive group
and use this cover. The equivalence `baseChangeCoeffEquiv` transports the
formula to coefficient points over $K$, using `center_baseChange` and
`HomScheme.mem_baseChange_basePoints_iff` to identify the centers.
