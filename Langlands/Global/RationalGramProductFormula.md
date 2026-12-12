# The product formula for rational trace Gram factors

The density factors `realRationalGramFactor` and `finiteRationalGramFactor`
are the square roots of the real absolute value and the finite absolute
values of a rational Gram determinant. For a nonzero determinant,
`hasProd_finiteRationalGramFactor` gives the inverse of the real factor as the
product of the finite factors. The proof uses the finite-place product
formula over `ℚ` and the multiplicativity of the nonnegative square root.

For a rational subspace with nondegenerate restricted regular trace form,
`hasProd_localSubspaceTraceHaar_coordinateMass` applies this result to its
finite trace Haar measures. Base change of the regular trace form identifies
each coordinate-lattice mass with the corresponding finite Gram factor.
`realRationalGramFactor_eq_sqrt_det_baseChange` identifies the same rational
determinant's real factor with the density in the base-changed real basis.
