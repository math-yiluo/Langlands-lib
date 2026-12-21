# Dependence of the spectral values on a real parameter

`SpectralVariationStatement` is an analytic lemma for the comparison of
weighted orbital integrals in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5 (pp. 194–196, after (2)) and
V.1.3 (p. 474). In real logarithmic coordinates, the residual root products
vary smoothly with the perturbation. The issue here is how this dependence
passes through evaluation at spectral zero, where the theta factors in
Arthur's sums may vanish.

Let the entries \(c_P(v,\Lambda)\) for each chamber be jointly smooth in
a parameter \(v\) in a real normed space and the real spectral coordinate
\(\Lambda\in a^*\). The spectral conventions are those of `GMFamily.cM`
and `GMFamily.dPrime`, which use the imaginary parameter \(i\Lambda\).

* For a root set \(R\) and Levi space \(a\), the filter of regular
  parameters at zero for `cM` is nontrivial. A single smooth function
  of \(v\) gives both the limit of `cM` and `familyZeroValue` at every
  \(v\) where the chamber entries form a `(G,M)`-family.
* For each index \(Q\) with `primeRegular R a Q` nonempty, the corresponding
  filter at zero is nontrivial. A single smooth function of \(v\) agrees
  with the value of `comparisonPrime` and with the limit of `dPrime`
  wherever that limit exists. Existence of this latter limit is a separate
  question.

This formulation is derived from finite homogeneity of the denominators.
On a fixed regular line, multiplication by a sufficiently large power of
its coordinate clears all poles. Repeated smooth division after subtracting
the constant term then gives smooth dependence of any finite limit. The
first part also uses the smooth extension theorem for `cM` of a family
(Arthur's Lemma 17.1 in the notation of `GMFamily.SmoothExtensionStatement`).
