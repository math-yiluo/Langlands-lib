# Entire regularization of real covered intertwining integrals

The divisor of the integral at a real place is the product of reciprocal
real Tate factors indexed by the positive input roots. For an integration
root \((a,b)\) of the upper unipotent subgroup for \(s\), the input pair
is \((s^{-1}b,s^{-1}a)\). In a length-additive adjacent step the factors
for the shorter element are carried along unchanged, and the new factor
comes from the simple root pulled back by the shorter permutation.

`kpRealCoveredCompactIntertwiningEntire` inducts on Weyl length at every
covered orthogonal point. The shorter integral has a finite-dimensional
compact profile on the dominant chamber, since its integrand does and
pointwise integration preserves this function space. Finite evaluations
of the regularized shorter integral give entire coefficients for that
profile. The cotangent comparison applies the rank-one integral to each
fixed angular amplitude in the resulting expansion.

In degree one the covered factor projection is injective, so these
amplitudes have finite Fourier expansions. Projecting to the Tate parity
preserves the shorter integral by its half-turn law and makes the rank-one
Tate regularization applicable term by term. In degree two the root parity
is even and the reciprocal real gamma factor regularizes every smooth
angular amplitude. This implements the length reduction of Kazhdan and
Patterson, *Metaplectic forms* (1984), Proposition I.6.1, with the exact
local Tate factors.

`kpRealCoveredIntertwiningEntire` uses positive Iwasawa decomposition at
the real place to extend the conclusion to any evaluation point. The
covered Borel law removes the upper unipotent term and moves the positive
diagonal through the inverse Weyl lift. The reordered diagonal is an
\(n\)-th power in the idele coordinates. Its inducing scalar is entire in
the parameter by the flat height formula. The inversion Jacobian is
constant, so these scalars multiply the numerator at the remaining
compact evaluation point.
