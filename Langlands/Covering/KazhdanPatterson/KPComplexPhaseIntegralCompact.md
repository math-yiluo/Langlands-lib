# Compact form of phase-twisted open-cell integrals

This module supplies two commutation properties of the phase-twisted open-cell integral
`phaseIntegral θ μ f g = ∫ f(w₀ u g) θ(u) d(entryHaar μ (r + 1))(u)` of `KPComplexPhaseIntegral`,
for a vector \(f\) of a standard module `complexStandardModule (r + 1) ds` whose exponents are
strictly dominant (`IsStrictlyDominant (complexPositionExponent ds) r`). They are used in the
injectivity proof of `KPComplexLongIntertwiningInjective`.

## Compact representation

Write \(w_0u = b\,k\) in Iwasawa form. The covariance of \(f\) gives
\(f(w_0ug) = \beta(w_0u)\,f(kg)\), where \(\beta\) is the Borel character of the module
(`apply_mul_eq_borelScalar`). The coefficient \(c(u)=\beta(w_0u)\,\theta(u)\) is continuous, nowhere
zero and integrable (the open-cell convergence theorem `complexJacquetOpenCellConvergence` applied
to the spherical majorant with the same absolute values). Pushing the measure
\(|c(u)|\,du\) forward along \(u\mapsto(k(w_0u),\ c(u)/|c(u)|)\) gives a finite measure \(\nu\) on
the compact space \(U(r+1)\times S^1\), and

\[ \texttt{phaseIntegral}\ \theta\ \mu\ f\ g = \int p_2\, f(p_1 g)\, d\nu(p)
\qquad(\texttt{openCellIntegral\_compact}). \]

These private lemmas repeat those of `KPComplexPhaseIntegral`, which are private there; the
extension `compactExtension` of the right side to invertible matrices is smooth, with derivative
under the integral sign (`compactExtension_regularity`, from the Library's compact-parameter
smoothness lemma).

## Results

- `rightDerivative_phaseIntegral`: if `f' = rightDerivative (matrixModel ℂ (r + 1)) X f` lies in
  the same standard module, then the right derivative of `phaseIntegral θ μ f` along \(X\) is
  `phaseIntegral θ μ f'`. The derivative of the compact extension at \(g\) is
  \(\int p_2\,Df(p_1g)\circ(p_1\cdot)\,d\nu\); applied to \(gX\) this is
  \(\int p_2\,(Xf)(p_1 g)\,d\nu\), the compact form of `phaseIntegral θ μ f'`.
- `phaseIntegral_eq_integral`: let \(Z\) be a compact second-countable Borel space with a finite
  measure \(\rho\), \(c\colon Z\to\mathbb C\) and \(k\colon Z\to GL_{r+1}(\mathbb C)\) continuous, and
  \(F,f\) in the standard module with \(f(x)=\int_Z c(z)F(xk(z))\,d\rho(z)\) for all \(x\). Then
  \(\texttt{phaseIntegral}\ \theta\ \mu\ f\ g=\int_Z c(z)\,\texttt{phaseIntegral}\ \theta\ \mu\ F\,(g\,k(z))\,d\rho(z)\).
  The proof writes both sides in compact form and applies Fubini on \(\nu\otimes\rho\); the
  integrand is continuous on a compact space, hence bounded and integrable for the finite
  product measure.
