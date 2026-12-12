# Integral Hermitian adjoints over valuation subrings

The definition `valuationSubringInvolution` restricts a coefficient
involution that preserves a field valuation to the corresponding
valuation subring.

The theorem `exists_integralHermitianAdjoint` considers a second-kind
involution on a full matrix algebra that preserves the standard matrix
order. It assumes every value of the valuation is realized by a fixed
scalar. The field-level adjoint comparison in `HermitianAdjointChart`
gives a nonsingular Hermitian Gram matrix \(G\). A conjugate transpose
permutes the matrix units, so order preservation implies that
\(G^{-1}E_{ij}G\) has integral entries. The matrix-order argument
`exists_integral_rescaling` then gives a scalar for which the rescaled
Gram matrix and its inverse are integral.

Replace this scalar by a fixed scalar of the same valuation. The
valuation bounds are unchanged, and the Gram matrix stays Hermitian.
The two integral matrices are inverse in the valuation subring, where
they define the required form with the original adjoint over the field.
