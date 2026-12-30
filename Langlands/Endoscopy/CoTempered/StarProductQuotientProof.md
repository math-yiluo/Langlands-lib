# Retaining the first factor in a simple product quotient

`starProductQuotient` proves [StarProductQuotientStatement](StarProductQuotient.md).
Given a surjection $W|_G\twoheadrightarrow\rho$, the goal is to find an
admissible irreducible $H$-representation $\tau$ and a surjection
$W\twoheadrightarrow\rho\boxtimes\tau$ of $G\times H$-representations.
The proof first passes to the maximal $\rho$-isotypic quotient. This step
ensures that a simple quotient chosen afterwards retains the prescribed
first factor.

## Constructing a nonzero quotient

[`ProjectionDistribution.compactOpenCofinal`](../../Representation/CompactCoefficient/CompactProjectionDistributionConstruction.md)
gives a compact open subgroup inside each open subgroup. The proof uses this for $G$ in the
[isotypic quotient construction](../../Representation/Smooth/IsotypicQuotient.md)
and for $G\times H$ when passing admissibility to quotients.

The restriction $W|_G$ is smooth. Since $\rho$ is irreducible, it has a
nonzero vector, and a preimage of this vector shows that the given
surjection is nonzero. Thus `nontrivial_bigThetaSpace_iff` makes the
multiplicity space $\Theta_W(\rho)$ nonzero. Here $\Theta_W(\rho)$ is the
space of $G$-coinvariants of $W|_G\otimes\rho^\vee$ with the action of $H$
induced from $W$. By `isotypicQuotientMap_surjective`, the canonical map
$$
\Phi\colon W\longrightarrow Q=\rho\boxtimes\Theta_W(\rho)
$$
is surjective. A tensor of two nonzero vectors witnesses $Q\ne 0$.

Admissibility and finite length pass from $W$ to $Q$ by
`Unramified.SphericalExistence.isAdmissible_of_surjective` and
`CentralCharacterQuotient.hasFiniteLength_of_surjective`.
Now `Classification.SegmentHeadSupport.exists_irreducible_quotient`
gives a simple quotient $q\colon Q\twoheadrightarrow Z$. It too is
admissible. [Admissible product factorization](../../Representation/Smooth/Factorization/TwoFactorExistenceProof.md)
gives an equivalence $e\colon Z\simeq\sigma\boxtimes\tau$ with both
factors admissible and irreducible.

## Identifying the first factor

The composite $f=e\circ q$ is nonzero since $q$ is onto and $Z\ne 0$.
`StarProductQuotient.cancel` chooses $x\otimes a$ with
$f(x\otimes a)\ne 0$, which exists because pure tensors span. Restriction
to $(g,1)$ makes both second factors trivial as $G$-representations. Some
coordinate $\lambda$ in a basis of the space of $\tau$ detects the image,
by `TensorMultiplicity.exists_coefficient_ne_zero`. Consequently
$$
u\longmapsto (1\otimes\lambda)f(u\otimes a)
$$
is a $G$-intertwiner $\rho\to\sigma$ that is nonzero at $x$. Irreducibility
of both first factors makes it bijective, yielding $d\colon\rho\simeq\sigma$.
This argument requires no irreducibility of $\Theta_W(\rho)$.

`StarProductQuotient.congr` tensors $d^{-1}$ with the identity on $\tau$.
The resulting composite
$$
W\xrightarrow{\Phi}Q\xrightarrow{q}Z\xrightarrow{e}\sigma\boxtimes\tau
\xrightarrow{d^{-1}\boxtimes 1}\rho\boxtimes\tau
$$
is surjective and has the specified $\rho$ as its first factor. The groups
may lie in separate universes, and all representation spaces stay in the
common carrier universe of $W$ and $\rho$.
