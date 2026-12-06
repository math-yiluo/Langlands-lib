# Separation by products of realized coefficients on norm-one block quotients

Take a nonempty finite list of general linear groups over a number
field with compact additive adelic quotient. On each block, use the
chosen quotient Haar measure on the norm-one rational quotient.
`GeneralLinearNormOneBlockSeparationStatement` concerns an \(L^2\)
class for the product of those measures. Assume that for each
coordinate, almost every slice with the other coordinates fixed is
the norm-one pullback of a canonical cuspidal class for that block.
If the integral pairing against every product of realized cuspidal
coefficients trivial on the positive split centres vanishes, the
class is zero.

`generalLinearNormOneRealizedCuspidalDensity` puts each slice in the
closed span of the corresponding block classes represented by
realized coefficients. Choosing a realizing vector for each factor
of a product test identifies that product almost everywhere with the
product of the chosen evaluations. Its pairing is the conjugate of
the Hilbert space inner product with the product class.
`Langlands.finiteProductL2SliceSeparation` now gives vanishing.
The function-level form `generalLinearNormOneBlockSeparation_ae`
uses the \(L^2\) class of a `MemLp` function and Fubini to transfer
the slice hypotheses to the class representative.

This is the finite-product consequence of the norm-one cuspidal
density theorem and the Hilbert space separation theorem.
