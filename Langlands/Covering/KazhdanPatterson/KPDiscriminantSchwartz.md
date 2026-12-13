# The discriminant-weighted norm of a Schwartz function

For a function $f$ on $\mathrm{GL}_r(F)$, `kpDiscriminantNorm` is the product
of $|f|$ with the reciprocal of `kpWeylDiscriminantFactor`. The reciprocal
is defined to be zero where the Weyl discriminant vanishes. The weighted norm
is measurable whenever $f$ is measurable.

For positive rank in characteristic zero, `integrableOn_kpDiscriminantNorm`
proves integrability on $0\leq\operatorname{ord}(\det g)<r$ for functions
in the Schwartz space defined by `minorSphericalWeight` and `matrixHeight`.
The argument specializes the linear discriminant estimate
`generalLinearSchwartzDiscriminantIntegrability_of_orbitalLogBound` using
`generalLinearSchwartzOrbitalLogBound`. For the exponent supplied by that
estimate, the finite Schwartz seminorm bounds the function by a multiple
of the minor weight times the corresponding height factor. The inequality
`minorSphericalWeight_le_rationalXi` and the identity
`rationalHeight_id_eq_matrixHeight` give the required integrable majorant.
