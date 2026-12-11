# Analytic lemmas for the finite Whittaker coefficient

General lemmas on meromorphy and products, and facts about the complex local factors that enter
Corollary II.2.4 of Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984),
§II.2, pp. 121–122. Meromorphy is the Library's `IsMeromorphicOn` of
`Langlands.Analysis.Meromorphic` (an open dense domain of holomorphy and local quotients
\(g f = h\) of holomorphic functions on connected open sets).

## Meromorphy and products

- `isMeromorphicOn_of_eqOn_div`: if \(g, h\) are entire, \(R\) is open and dense, \(g \neq 0\) on
  \(R\) and \(f = h/g\) on \(R\), then \(f\) is meromorphic with domain of holomorphy \(R\).
  Proof: on \(R\), \(f\) agrees near each point with the differentiable function \(h g^{-1}\); the
  local quotient is \(g f = h\) on all of the space, with \(g\) nonzero at a point of \(R\).
- `isMeromorphicOn_comp_affine`: if \(e\) is meromorphic on \(\mathbb C\) (Mathlib's
  `MeromorphicOn e univ`), \(\ell\) is a nonzero continuous linear form, \(R\) is open and dense and
  \(e\) is analytic at \(b + \ell(x)\) for \(x \in R\), then \(x \mapsto e(b + \ell(x))\) is
  meromorphic with domain of holomorphy \(R\). Proof: at \(x_0\) the function
  \((\ell(x) - \ell(x_0))^k e(b + \ell(x))\) is analytic near \(x_0\) for the order \(k\) of the
  pole of \(e\); on a ball where it is analytic it is the numerator, with denominator
  \((\ell(x) - \ell(x_0))^k\), which is nonzero somewhere in the ball because
  \(\{\ell \neq \ell(x_0)\}\) is dense.
- `differentiableAt_finset_prod_fun`, `differentiable_finset_prod_fun`: finite products of
  (pointwise) differentiable functions are differentiable.

## The complex local factors

Write \(L_{\mathbb C}(d, a) = \pi\,\Gamma_{\mathbb C}(a + |d|/2)\) (`kpComplexLFactor`),
\(\Gamma^n_{\mathbb C}(t) = \prod_{i<j} \prod_{m=1}^{n-1} L_{\mathbb C}(k_i - k_j, t_i - t_j + m/n)\)
(`kpComplexMetaplecticGammaFactor`), the \(L\)-product
\(\prod_{i<j} L_{\mathbb C}(n(k_i - k_j), 1 + n(t_i - t_j))\) (`kpComplexMetaplecticLProduct`), and
the normalizing factor \(\Gamma^n_{\mathbb C}(t)^{-1}\) times the \(L\)-product
(`kpComplexNormalizedWhittakerFactor`).

- `kpComplexNormalizedWhittakerFactor_inv`: the reciprocal of the normalizing factor is
  \(\Gamma^n_{\mathbb C}\) times the reciprocal of the \(L\)-product.
- `differentiable_kpComplexLFactor_inv`, `differentiable_kpComplexMetaplecticLProduct_inv`,
  `differentiable_kpComplexMetaplecticGammaFactor_inv`: the reciprocals are entire, because
  \(1/\Gamma_{\mathbb C}\) is entire (`Complex.differentiable_Gammaℂ_inv`).
- `isOpen_setOf_neg_inv_lt_re_sub`, `neg_inv_lt_re_sub_of_mem_closedDominant`: the set of \(t\) with
  \(\operatorname{Re}(t_i - t_j) > -1/n\) for \(i < j\) is open and contains the closed dominant
  region `kpComplexClosedDominantRegion r` (for \(n > 0\)).
- `re_pos_kpComplexMetaplecticGammaArgument`, `differentiableAt_kpComplexMetaplecticGammaFactor`,
  `kpComplexMetaplecticGammaFactor_ne_zero`, `kpComplexMetaplecticLProduct_ne_zero`: on that set
  every Gamma argument of \(\Gamma^n_{\mathbb C}\) and of the \(L\)-product has positive real part
  (since \(m/n \ge 1/n\) and \(1 + n\operatorname{Re}(t_i - t_j) > 0\)), so \(\Gamma^n_{\mathbb C}\)
  is holomorphic and nonzero there and the \(L\)-product is nonzero there.

## Positivity at the exceptional parameters

Here \(\mathbb C\) carries Mathlib's order `ComplexOrder` (\(0 < z\) means \(z\) is a positive real
number).

- `complex_inv_pos`, `Gammaℂ_ofReal_pos` (\(\Gamma_{\mathbb C}(x) = 2(2\pi)^{-x}\Gamma(x) > 0\) for
  real \(x > 0\)), `kpComplexLFactor_pos`, `gammaComplex_denominator_pos` (the reciprocal
  `gammaComplex.denominator` of \(\Gamma_{\mathbb C}\) is positive at real \(x > 0\)).
- `kpComplexNormalizedWhittakerFactor_pos`: if \(k_i = k_j\) and \(n(t_i - t_j) = j - i\) for
  \(i < j\), the normalizing factor is positive: every Gamma argument is the positive real number
  \((j - i + m)/n\), respectively \(1 + j - i\).

These lemmas are internal steps used in `KPFiniteWhittakerContinuationReduction`; the facts
about \(\Gamma\) are standard.
