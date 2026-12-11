# Spherical integral majorant for normalized induction

The compact-model coefficient is the integral over the ambient maximal
compact group of the inner product of two continuous representatives,
with the second evaluated at the inverse translate. For each
compact-finite induced vector, its values on the compact group span a
finite-dimensional space of compact-finite vectors for the zero Levi.
The proof applies the tempered spherical bound to the finitely many
coefficients of bases for the two value spans. This gives one constant
for all the compact values in the integral.

The parabolic factorization of the inverse translate gives the
normalization factor and the real parameter through equivariance of
the continuous representative. The zero-Levi spherical bound then
gives an average over the maximal compact group of the zero Levi.
`standard_iwasawa_projection` and `standard_rho_add` identify its
integrand, including the normalization factor, with the ambient
`parameterWeight`. The zero-Levi split coordinate is trace-orthogonal
to the inducing parameter in the standard split part. Fubini, inversion,
and left invariance of ambient compact Haar measure reduce the two
compact integrals to the single integral in `inducedCoefficient_majorant`.

The compact-model calculation and the spherical average over the Levi
follow Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.4.8,
pp. 85–86. The logarithm and the spherical function use the minimal-pair
conventions of IV.1.1, p. 75.
