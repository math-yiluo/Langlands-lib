# Domination, absolute convergence and smoothness of the intertwining integrals of GL_r(ℂ)

This module proves the analytic half of Proposition I.6.1 of Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 102, over \(\mathbb C\): on the
region `kpComplexIntertwiningRegion σ` the intertwining integral
\[
(I_wf)(g)=\int_{N^*(w)} f(w^{-1}n\,g)\,dn
\]
(`kpComplexIntertwiningIntegral σ f g`, module `KPComplexJacquetFunctionalEquationStatement`)
converges absolutely for every \(f\) in the smooth principal series of \((k,s)\), and is a smooth
function of \(g\). The covariance of \(I_wf\) and the holomorphy in \(s\) are proved in
`KPComplexIntertwiningConvergence`.

The principal series is `principalSeries ℂ r (kpComplexCharacterFamily k s)` of
`Langlands.Representation.Archimedean.StandardModule`: smooth \(f\) with
\(f(\mathrm{diag}(a)\,u\,g)=\chi(a)f(g)\), where \(\chi\) is `principalSeriesCharacter`, the
characters \(z\mapsto (z/|z|)^{k_i}|z|_{\mathbb C}^{s_i}\) times \(\delta^{1/2}\).

## The exponent of the principal series

- `kpComplexExponent s` is \(e_i=2\operatorname{Re}s_i+(r-1)-2i\), \(i=0,\dots,r-1\).
- `norm_kpComplexCharacter`: \(\lvert(z/|z|)^k\,|z|_{\mathbb C}^{s}\rvert=\lVert z\rVert^{2\operatorname{Re}s}\).
- `kpComplexCharacterFamily_apply`: the family evaluated at \(i<r\) is
  `kpComplexCharacter (k i) (s i)`.
- `norm_principalSeriesCharacter_kp`: \(\lvert\chi(a)\rvert=\prod_i\lVert a_i\rVert^{e_i}\), the
  factor \(\delta^{1/2}\) contributing \((r-1)-2i\) to \(e_i\).

## Domination by the spherical weight

Let \(\varphi_e\) be the spherical weight `sphericalWeight e` of
`Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight`, so
that \(\varphi_e(\mathrm{diag}(a)\,u\,\kappa)=\prod_i\lVert a_i\rVert^{e_i}\) for \(u\) upper
unipotent and \(\kappa\in U(r)\) (`sphericalWeight_iwasawa`).

- `isCompact_unitaryCompact_complex`: \(U(r)\) (`unitaryCompact ℂ r`) is compact.
- `norm_apply_mul_le_sphericalWeight`: if \(\lvert f(\kappa g)\rvert\le C\) for all
  \(\kappa\in U(r)\), then \(\lvert f(hg)\rvert\le\varphi_e(h)\,C\) for every \(h\), with
  \(e\) = `kpComplexExponent s`. Proof: write \(h=\mathrm{diag}(a)\,u\,\kappa\)
  (`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`) and use the
  covariance of \(f\) and `norm_principalSeriesCharacter_kp`.
- `exists_nhds_unitaryCompact_bound`: for continuous \(f\) and \(g_0\) there is \(C\) with
  \(\lvert f(\kappa g)\rvert\le C\) for all \(\kappa\in U(r)\) and all \(g\) near \(g_0\)
  (compactness of \(U(r)\) and continuity of \((g,\kappa)\mapsto f(\kappa g)\)).

## Convergence

- `rootCondition_kpComplexExponent`: for \(r=m+1\) and \(s\) in the region of \(\sigma\), the
  exponent satisfies `PositiveIntertwining.RootCondition ℂ σ`, that is
  \(e_i-e_j>2(j-i)\) for \(i<j\) with \(\sigma(j)<\sigma(i)\); indeed
  \(e_i-e_j=2\operatorname{Re}(s_i-s_j)+2(j-i)\).
- `integrable_sphericalWeight_kp`: on the region,
  \(x\mapsto\varphi_e(w^{-1}n(x)\,y)\) is integrable for `kpComplexCoordinateMeasure`. For
  \(r=m+1\) this is `positiveIntegral_spherical_lt_top` of
  `Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence`
  (the measure on each coordinate is `complexStandardMeasure`, an additive Haar measure); for
  \(r=0\) the measure is a Dirac mass.
- `exists_nhds_integrable_bound`: on the region, near every \(g_0\) the integrand
  \(x\mapsto f(w^{-1}n(x)\,g)\) is bounded, uniformly in \(g\), by the integrable function
  \(x\mapsto C\,\varphi_e(w^{-1}n(x))\), with \(C\) from `exists_nhds_unitaryCompact_bound`.
- `integrable_kpComplexIntertwiningIntegrand` (**absolute convergence**): on the region the
  integrand of `kpComplexIntertwiningIntegral σ f g` is integrable for every \(g\).

## Smoothness

`contMDiff_kpComplexIntertwiningIntegral`: on the region, `kpComplexIntertwiningIntegral σ f` is
a \(C^\infty\) function on \(\mathrm{GL}_r(\mathbb C)\). The proof applies
`contMDiff_integral_of_dominated_invariantDerivatives` of
`Langlands.Geometry.Manifold.SmoothGroupParametricIntegral` to the whole principal series: the
principal series is stable under the right derivatives `rightDerivative`
(`rightDerivative_mem_principalSeries`), the right derivative of a left translate is the left
translate of the right derivative (`groupDirectionalValue_leftTranslation`), and every member
satisfies the locally uniform domination above.
