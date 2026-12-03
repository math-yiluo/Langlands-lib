# Finite-place localization of the power of the adelic reduced norm

`divisionZetaNormLocalization` gives the norm-power factorization in the
unit-group integrand of `DivisionGlobalZetaFunctionalEquationStatement`.
Split off a finite list of distinct finite places. For an adelic point written
as the product of the inserted local points and a complementary point,
`|Nrd(g)|^s` is the product of the normalized local powers and the power at
the complementary point.

The affine points formula for the reduced norm identifies the norm in
`DivisionZeta.reducedNormAbs` with the norm of the reduced-norm character.
`characterNorm_ofPlace` then gives its restriction to an inserted finite
local point. Since the norm values are nonnegative real numbers, complex
powers multiply by `Complex.mul_cpow_ofReal_nonneg`. This yields the
power homomorphism and hence the finite product formula.

`finiteReducedNormAbs_eq_normalizedAbs` identifies the native completion
norm of the local value with the residue-normalized absolute value of the
reduced norm of the scalar-extended algebra. The proof uses compatibility
of reduced norm with scalar extension and the comparison of the normalized
absolute value with the completion norm. The factorization implements the reduced-norm
power in Godement–Jacquet, *Zeta Functions of Simple Algebras* (1972),
§13, equation (13.2), and the factorization in the proof of Corollary 13.8.
