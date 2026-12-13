# The elliptic coefficient trace identity on a determinant window

`KPEllipticCoefficientTraceStatement` is the covered analogue of the normalized case of `BaseChange.EllipticCoefficientTraceStatement`. The normalization uses the determinant window from `KPDeterminantWindow` for integration modulo the actual center. It is an intermediate assertion in the coefficient approach to the elliptic relations of Flicker–Kazhdan (1986), §24.

## Statement

Take the characteristic zero local field, degree, Hilbert pairing in either orientation, Steinberg data, determinant twist, local splitting data and faithful character as in `KPEllipticOrthogonalityStatement`. Let $\rho$ and $\pi$ be irreducible genuine representations square-integrable modulo the center with the same unitary central character. Fix a Haar measure on the central quotient and a two-sided Haar measure on the cover whose restriction to the determinant window pushes forward to it. Let $d$ be a formal degree for $\pi$ relative to the quotient measure. Take a vector $v$ and a smooth functional $\ell$ for $\pi$ with $\ell(v)=1$.

The assertion is that the product of the regular elliptic character of $\rho$, extended by zero, with

$$1_{\mathrm{window}}(g)\,d\,\overline{\ell(\pi(g)v)}$$

is integrable on the cover and has integral one if $\rho$ and $\pi$ are equivalent and zero otherwise.

## Reduction

`kpEllipticTestFunction_of_coefficientTrace` assumes this assertion. It chooses the upstairs measure by `exists_haar_kpWindowCentralMeasure`, the normalized pair by smooth dual separation and the formal degree by `kpCentralFormalDegree`. The scaled conjugate coefficient is continuous and transforms by the inverse of the genuine character since its values on the kernel use roots of unity. The trace assertion provides integrability and the trace evaluation.

For the orbital condition, `hasBoundedContinuousOrbitalAverage_of_kpSquareIntegrable` supplies continuity at each regular elliptic element and a local uniform bound on absolute orbital integrals. Applying `integral_ellipticTestCoefficient_centralConj` with the chosen measures gives the conjugate character of $\pi$. This proves the test function criterion under the trace hypothesis. `kpEllipticOrthogonality_of_coefficientTrace` then invokes `kpEllipticOrthogonality_of_testFunction` with the additional hypothesis `KPCharacterLocalIntegrabilityStatement`.
