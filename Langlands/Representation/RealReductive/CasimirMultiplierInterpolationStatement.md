# Finite interpolation of Casimir multipliers

`CasimirMultiplierInterpolationStatement` combines pointwise normalization on a
finite set of complex numbers. If each point admits an even smooth multiplier
profile supported in an interval of radius at most `r` whose transform is one
at that point, then a single profile of radius `r` has transform one at every
point of the set.

This extends the use of normalization at one Casimir value in Labesse,
*Pseudo-coefficients très cuspidaux et K-théorie*, §7, proof of Proposition 12,
printed p. 616. Multiplication of the transform by `w - c` corresponds to
applying the second derivative minus `c` to the profile. This realizes the
factors of Lagrange interpolation within the original radius bound.
