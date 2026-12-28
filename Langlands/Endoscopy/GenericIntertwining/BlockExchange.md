# Common radical and quotient measures for block permutations

This module constructs the measured exchange used for the GL steps
in AGIKMS v3, §1.7, p. 24 and §2.3, pp. 41–42. It treats the
unnormalized integrals that precede the adjacent scalar comparison
with Arthur, §2.3, pp. 82–83. The field is nonarchimedean. The block
shape and block permutation are arbitrary.

`blockTarget` is the same-Levi parabolic with radical given by the
matrix model `targetRadical`. `blockTarget_eq` identifies it with
the pullback of the permuted standard parabolic by the signed Weyl
representative. `half_standard` uses the general linear modulus
comparison. `half_target` transports the actual half character and
uses conjugation on the embedded block Levi. Thus `half_product`
identifies the coefficient of the Hermitian kernel with the product
of the two positive square roots in `weylPairingCoefficient`.

`forwardQuotientMeasure` and `reverseQuotientMeasure` are the images of the products
of a single additive Haar measure on the corresponding inversion
entries. The reverse coordinates use the inverse block permutation
in the permuted shape and the product of the two signed representatives
to return to source coordinates. Both quotient projections are measured.
Only the common coordinate measure is rescaled by the reciprocal of
the integral full radical mass.

`blockExchange` uses the product decompositions in `WeylRadicalMeasures`,
the compact factorizations in `WeylIwasawa`, and the normalized radical
and Levi measures. The target radical and forward slice change of
variables are the two conjugation identities of `WeylModulusMeasure`.
The ratio is the block modulus identity of `WeylBlockModulus`.
`pairedIntegrals` verifies the measure class assumptions and constructs
`PairedIntegrals` from the two `Realizes` hypotheses with these explicit
quotient measures. It does not assert convergence or continuation.
