# Cartan terms in a quadratic comparison

When the zero group is full, `cartanQuadraticIntegral` is a function of scale. For a measure on the Cartan algebra, a quotient measure and a multiplier $w$, it integrates
$$e^{i B(X,X)/s^2}\, w(X) |D(\exp X)| O_{\exp X}(f),$$
where $B$ is the negative trace pairing. This is the expression obtained by inserting a quadratic phase and a cutoff in the Weyl integrand in exponential coordinates. Any scalar normalization can be included in $w$.

## Positive split rank

The exponential of an element of the Cartan algebra belongs to the Cartan subgroup by commutativity. Under `HasVanishingSplitOrbitalIntegrals`, at a theta-stable Cartan of positive split rank and with compatible measures the integrand is zero everywhere. At regular group elements the orbital integral vanishes by hypothesis. At all other elements the Weyl discriminant vanishes. Thus `cartanQuadraticIntegral` is identically zero for any multiplier in this case.

## Approximation

`cartanQuadraticIntegral_sub` puts a difference of these integrals under the integral sign, assuming integrability of each weighted amplitude. The phase exponential is continuous of norm one, so multiplication by it preserves integrability.

Assume `LocalCartanOrbitalContinuityStatement` and its group and measure hypotheses. Then `exists_cartanQuadraticError` gives a positive radius independent of the test functions. For any smooth compactly supported multiplier whose closed support is inside that ball, take a sequence of Schwartz functions converging in all mixed seminorms to another Schwartz function. Assume integrability of the weighted amplitudes for the sequence and its limit. The differences of their Cartan terms then satisfy `IsQuadraticError` with dimension the Lie rank. Indeed, apply `VanishingDerivativesOn.cutoff` to extend the local derivative estimates for the differences to the whole regular cone. The common support bound and `isQuadraticError_cartan` give the result.
