# The product slope chamber formula for tensor characters

`compactJacquetExternalChamber` works over a specified finite extension
`F` of `ℚₚ` with a continuous character `κ : Fˣ → S¹`. Each admissible
general linear factor has a nonzero endomorphism `Aᵢ` with
`ρᵢ(g) ∘ Aᵢ = κ(det g) · (Aᵢ ∘ ρᵢ(g))` for every `g`. The
normalized Jacquet modules of the factors and the normalized refined
Jacquet module are admissible. The supplied character densities are
locally constant at regular semisimple elements of the factors and at
blockwise regular semisimple elements of the inner Levis.

The product of the factor densities represents the external tensor twisted
trace. In product coordinates on the refined Levi, the product of the
factor Jacquet densities represents the normalized refined Jacquet twisted
trace. The latter follows from `kappaRefinedJacquetTensor` and its
compatibility with the descended endomorphism.

The integral of an outer Levi test against the tensor density on the
product of the ambient slope saturations equals the integral of its
weighted refined constant term against the Jacquet density on the product
of the inner Levi chambers. The Haar measures give the products of the
block integral subgroups volume one.
`compactJacquetChamberIntegral_of_characterFunctions` supplies the factor
identities. Local integrability of the densities and compact support of
the tests and their constant terms give the restricted integrability
hypotheses for `compactJacquetProductChamberIntegrals`.

This is the product-group application of the chamber comparison in Clozel,
*The fundamental lemma for stable base change*, §2.1, proof of Proposition 2.1.
