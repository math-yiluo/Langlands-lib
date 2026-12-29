# Adjoint coefficient weights in Jacquet integrals

`JacquetWeightIntegrability` starts from absolute convergence of the
Jacquet integral on all smooth sections on a translated positive cone.
It assumes that the opposite subgroup of the cell is the opposite
radical of the parabolic pair. For every function \(f\) in the complex
algebra `R.adCoeffAlgebra`, the conclusion is absolute convergence
after inserting the factor \(f(n^{-1}w)\) in the original integral,
with \(w\) the cell representative. The new cone may depend on \(f\),
and it works for all smooth sections.

This is an internal estimate for differentiating the determinant
moments of `JacquetMomentSpaces`. By
`ParabolicPair.nilradicalCoeffSpace_le_adCoeffAlgebra` the coefficient
algebra contains the determinant weights. Writing derivatives in
coordinates at the evaluation point introduces additional adjoint
coefficients. The estimate allows such products while retaining the
same inducing functional, character and Haar measure.
