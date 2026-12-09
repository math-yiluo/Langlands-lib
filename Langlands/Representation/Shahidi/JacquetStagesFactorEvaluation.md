# Factor evaluations for Jacquet induction in stages

`productFunctional_pairFactorFunctional` identifies the product of two
factor forms with the form used in the two-block Jacquet integrand.
`oneBlockInductionEquiv_functional_eval` uses evaluation at the identity
and the singleton tensor equivalence. After the equivalence, the form on
the one inducing factor evaluates as the product form on the singleton
coefficient tensor.

`normalizedProductInducedEquiv_functional_eval` pulls an indexed product
form back along a factorwise induced equivalence. The evaluation of the
intertwiner is the tensor of the factor maps applied at the same group
element. The resulting product form is the tensor of their pullbacks.

`determinantNorm_twoBlockCellPoint` uses the determinant norm of the
Weyl representative times the exchanged radical element over the canonical
p-adic data. `leviHalfModulus_twoBlocks_eq_one` evaluates the normalized
half-modulus at Levi entries whose determinant norms are one. These give
the scalar used for an inner open-cell evaluation in the outer Levi. The
cell is the one in Shahidi, *Fourier transforms of intertwining operators
and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), p. 72, (0.2).
