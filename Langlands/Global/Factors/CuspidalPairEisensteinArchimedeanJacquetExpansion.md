# Finite expansions of averaged inducing data

The module realizes the product of two cusp forms, and the product of their Whittaker coefficients at finite identity, as functions on the adelic Levi. `pairFunction_mul_compact` and `pairWhittaker_mul_compact` expand their compact translates by the two finite compact orbit expansions. The identities use the ordered block projections and equivariance of cusp functions and Whittaker coefficients. `pairFunction_mul_finite` treats the separate finite right translation by acting on the two cusp vectors.

For a continuous \(a\), each product term has an integrable coefficient on the compact Levi. `compactCoefficient` integrates \(a(\kappa k_\infty)\) against the two coordinate functions evaluated at the inverses of the compact block components. `compactDatum_expand` integrates the finite expansion term by term. `integrable_integrand_expand` uses the same expansion to prove integrability whenever the given product function has the stated translation law.

This is a derived compact-picture calculation for the Library's adelic lift of archimedean data. The lift takes the place of the factorization into local Whittaker functions in Shahidi, *On certain L-functions* (1981), proof of Theorem 5.1, pp. 351–352 (PDF pp. 56–57). The expansion follows from compact orbit finiteness and gives adelic Levi slices as finite sums of products.
