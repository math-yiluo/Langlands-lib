# Injectivity of the long intertwining integral on the exceptional principal series

This module proves the third assertion of `KPComplexExceptionalWhittakerStatement`
(Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.4(c), complex case): for continuous
characters \(\chi_0,\dots,\chi_m\) of \(\mathbb C^\times\) with `IsKPComplexExceptional m n` and
\(m+1\le n\), and every Haar measure \(\mu\) on the upper unipotent group (Borel structure), a vector
\(f\) of `principalSeries ℂ (m + 1) χ` whose long intertwining integral
`kpComplexLongIntertwiningIntegral μ f` vanishes identically is zero (`longIntertwining_injective`).

## The map on \(U(m+1)\)-finite vectors

- `phaseIntegral_rightTranslation`: right translation commutes with `phaseIntegral θ μ`.
- `integrable_trivialPhaseIntegrand`: the integrand \(u\mapsto f(w_0ug)\) is integrable for
  `entryHaar lebesgueHaar (m + 1)` (from `integrable_longIntertwining`).
- `longIntertwiningLinear` is the linear map \(f\mapsto\) `phaseIntegral (trivialPhase m) lebesgueHaar f`
  on the \(U(m+1)\)-finite vectors of `complexStandardModule (m + 1) (exceptionalData m χ hχ)`, and
  `longIntertwiningLinear_mem` shows its values are \(U(m+1)\)-finite vectors of the standard module
  of the reversed data: they lie in that module by `longIntertwining_mem`, and the right
  translates of the image of \(f\) are the images of the right translates of \(f\), which span a
  finite-dimensional space.
- `longIntertwiningKFinite` is the corestricted linear map, and
  `isComplexStandardIntertwining_longIntertwiningKFinite` shows it is a \((\mathfrak g,K)\)-intertwining
  map: \(K\)-equivariance is `phaseIntegral_rightTranslation`, and \(\mathfrak g\)-equivariance is
  `rightDerivative_phaseIntegral` (the right derivative of a \(K\)-finite vector is again one).

## Injectivity

- `injective_longIntertwiningKFinite` (\(m+1\le n\)): the kernel is a \((\mathfrak g,K)\)-submodule
  (`isGKSubmodule_ker_of_intertwine`). The \(U(m+1)\)-finite vectors of the exceptional standard
  module form an irreducible \((\mathfrak g,K)\)-module, by `complexStandardIrreducibleCriterion`:
  the exceptional data are in the Langlands order and unlinked
  (`isComplexLanglandsOrdered_exceptionalData`, `isComplexUnlinked_exceptionalData`). So the kernel
  is zero or everything, and `exists_kFinite_longIntertwining_ne_zero` excludes everything.
- `eq_zero_of_phaseIntegral_eq_zero` (\(m+1\le n\)): a smooth vector \(F\) of the exceptional
  standard module with `phaseIntegral (trivialPhase m) lebesgueHaar F = 0` is zero. Let \(\varphi\)
  be the restriction of \(F\) to \(U(m+1)\). For \(\varepsilon>0\), `complexCentralPolynomialWeight`
  gives a central polynomial weight \(w\) on \(U(m+1)\) of mass one and moment at most \(\varepsilon\);
  `exists_standard_convolution` gives a \(U(m+1)\)-finite vector \(f(x)=\int w(k)F(xk)\,dk\).
  By `phaseIntegral_eq_integral` the long intertwining integral of \(f\) is the same average of the
  translates of that of \(F\), hence zero, so \(f=0\) by injectivity on \(K\)-finite vectors. The
  error estimate `convolution_error`, with the difference bound of
  `exists_smooth_compact_difference_bound`, gives \(|\varphi(k)|=|\varphi(k)-(w*\varphi)(k)|\le D\varepsilon\)
  for a constant \(D\) independent of \(\varepsilon\), so \(\varphi=0\). The Iwasawa decomposition
  \(x=a\,u\,k\) and covariance of \(F\) give \(F=0\).
- `longIntertwining_injective`: every Haar measure is \(c\cdot\)`entryHaar lebesgueHaar (m + 1)` with
  \(c>0\) (`exists_eq_smul_entryHaar`), the integral scales by \(c\) (`longIntertwining_smul_measure`)
  and equals the trivial-phase integral (`longIntertwining_entryHaar_eq_phaseIntegral`); the
  principal series is the exceptional standard module (`principalSeries_eq_exceptionalData`).
