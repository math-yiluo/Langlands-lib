# Product compact tests of Levi coefficient functions

For a finite-translation weight on a block's unitary group,
`Block.exists_compactTestExpansion` uses the faithful-realization
interpolation formula with the original realization on the left,
evaluated at the identity. Its coefficients and evaluation points apply
to every compact-finite vector and every right shift.

`leviCompactTest_eq_sum` combines these formulas for a product of weights
and the product of their compact measures. On a pure tensor the integral
is a product of the block integrals. Expanding the product of sums gives
one term for every tuple of block evaluation points. Both expressions
extend by linearity to the span of the pure tensors because the compact
integrands are continuous.
