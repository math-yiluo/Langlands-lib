# Prescribed integral matrices of a continuous representation

`IntegralMatrices.monoidHomOfPrescribedMatrices` uses a basis of a
`PadicAlgCl ℓ`-representation and a supplied matrix for each group element
over the ring of integers `𝒪_E` of a subextension. If the matrices give
the representation in that basis after the inclusion into `PadicAlgCl ℓ`,
they form a monoid homomorphism over `𝒪_E`. The proof uses injectivity of
the inclusion and the matrix identities for the original representation.

Continuity of the matrix coefficients of the representation gives
continuity of the supplied entries for the subspace topology on `𝒪_E`.
The reductions modulo `ℓ^m` and modulo the maximal ideal are continuous
by the continuity of the corresponding ring maps. A continuous action
by matrices over a discrete ring has open kernel, since the singleton
of the identity matrix is open for a finite set of indices.

`ker_integersToFiniteField` applies when the subextension is finite.
The kernel of a ring map to a finite field is prime and contains the
nonzero integer given by the characteristic of the target. In the
one-dimensional local ring `𝒪_E`, such a prime is the maximal ideal.
That ideal contains ℓ, so `charP_integersToFiniteField` concludes that
the target has characteristic ℓ.
