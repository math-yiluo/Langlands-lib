# Degree two with discrete coefficients

`DiscreteH2` gives a multiplicative model of the continuous cohomology
appearing in T. Kaletha, *Global rigid inner forms* (2018), §3.6,
(3.18). For a topological group $\Gamma$ acting continuously on a
discrete abelian group $A$, use the subgroup of locally constant
functions $c:\Gamma^2\to A$ satisfying $c(1,1)=1$ and
$$
c(\sigma\tau,\upsilon)c(\sigma,\tau)
={}^{\sigma}c(\tau,\upsilon)c(\sigma,\tau\upsilon).
$$
Take the quotient by those functions admitting a locally constant
$b:\Gamma\to A$ such that $c(\sigma,\tau)b(\sigma\tau)=b(\sigma){}^\sigma b(\tau)$.
The subgroup laws follow by multiplying or inverting the equations
pointwise, using commutativity. These definitions and proofs make sense
for any topology on $\Gamma$ and any action by automorphisms, since
local constancy is imposed directly on the functions in each subgroup.

`mk_eq_one_iff` reads off the coboundary condition. Applying this
criterion to $c/d$ gives `mk_eq_iff`, in the convention
$$
c(\sigma,\tau)b(\sigma\tau)=b(\sigma){}^\sigma b(\tau)d(\sigma,\tau).
$$
For a continuous homomorphism $\alpha:\Delta\to\Gamma$ and an
equivariant coefficient homomorphism $f:A\to B$ over $\alpha$,
`map` applies $f$ after restriction along $\alpha$. The images of
cocycles and coboundaries satisfy the same identities by equivariance.
The identity and composition laws follow on representatives, which
exist for every class by `mk_surjective`.
