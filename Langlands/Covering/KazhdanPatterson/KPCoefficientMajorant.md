# Determinant-shell majorants for genuine coefficients

`kpCoefficientNorm` takes the complex-valued norm of a matrix coefficient
on the set-theoretic section of a central cocycle extension of $GL_r(F)$
by $\mu_n(F)$. The lift is immaterial for a genuine representation when
$n$ is nonzero in $F$, since the kernel acts by complex scalars of norm one.
This gives the projection identity without assuming any regularity of the section.

For an admissible representation, the common open stabilizer of the vector
and smooth functional projects to an open subgroup. A compact open subgroup
inside its intersection with $\ker |\det|$ fixes the descended norm on both
sides. The proof lifts the two translating elements independently.

`exists_kpCoefficientNorm_schwartz` adapts the determinant cutoff in
`BaseChange.ellipticOrbitalCoefficientContinuityReduction` to this norm.
Assume rapid decrease of all smooth coefficients on the inverse image of
$\ker |\det|$, for the pullbacks of `minorSphericalWeight` and `matrixHeight`.
The translated dual functional supplies the required decay for each left
translate downstairs. Applying the translation weight estimate with a
singleton cutoff on the discrete determinant quotient gives a continuous
Schwartz function agreeing with the norm on the specified shell.

In characteristic zero, for positive rank and a regular elliptic projection,
`hasBoundedContinuousOrbitalAverage_of_kpCoefficient` applies
`hasBoundedContinuousOrbitalAverage_of_schwartzMajorant`. All conjugates
of points in the open determinant shell are still in that shell. Thus the
majorant equals the required norm on nearby orbits. This proves local
boundedness of the orbital integrals of the norm and continuity of the
orbital average, conditional on the rapid decrease hypothesis.
