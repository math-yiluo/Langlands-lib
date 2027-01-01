# Integral conjugacy via a monic annihilator

The theorem `Langlands.Endoscopy.Transfer.Exponential.integralConjugacy` proves
`IntegralConjugacyStatement`.

For the topological assertion, intersect the coefficient conditions in degrees
$0$ through $n$. Higher coefficients vanish by `Matrix.charpoly_natDegree_eq_dim`.
`BaseChange.continuous_matrix_charpoly_coeff` gives continuity of each coefficient.
Each condition thus pulls back the clopen valuation ring by a continuous function.

Suppose the characteristic polynomial of $A$ has coefficients in the valuation
ring $O$. Apply
`LinearAlgebra.DivisionMatrixIntegerConjugation.exists_units_conj_integral_of_aeval`
with the division ring equal to $F$ and the monic polynomial equal to the
characteristic polynomial of $A$. Cayley–Hamilton gives the required vanishing
of its evaluation at $A$. The conclusion gives a change of basis with integral
entries for the transformed matrix, just as in the stable lattice criterion.

Conversely, the characteristic polynomial is unchanged by conjugation.
`IntegralMatrixReduction.charpoly_eq_map` expresses the characteristic
polynomial of the integral conjugate as the image of a polynomial over $O$,
which proves the coefficient condition in every degree.
