# Composition of the intertwining integrals of GL_r(ℂ) and the factor of the functional equation

This module is about the intertwining integrals
\((I_w f)(g)=\int_{N^*(w)} f(w^{-1}ng)\,dn\) (`kpComplexIntertwiningIntegral`) and the factor
`kpComplexJacquetFactor` of Theorem I.6.6 of Kazhdan and Patterson, *Metaplectic forms*, §I.6.
Both are defined in `KPComplexJacquetFunctionalEquationStatement`.

## Intertwining integrals

- \(I_1f=f\) (`kpComplexIntertwiningIntegral_one`). For \(w=1\) there are no inversions, so
  the integral is over the one-point space.
- *Composition* (`kpComplexIntertwiningIntegral_mul`). Suppose the product \(w_1w_2\) is
  length-additive, that is, `permutationInversionCount` adds. Let \(f\) be continuous, and suppose
  the integral of \(w_1w_2\) converges absolutely at \(g\). Then
  \(I_{w_1w_2}f(g)=I_{w_1}(I_{w_2}f)(g)\). The proof uses the Library's
  `Langlands.GeneralLinear.inversionProduct_measurePreserving`: the map
  \((a_2,a_1)\mapsto w_1a_2w_1^{-1}a_1\) from \(N^*(w_2)\times N^*(w_1)\) to \(N^*(w_1w_2)\)
  preserves the coordinate measures. Fubini's theorem (`integral_prod_symm`) then applies.
- \(I_\sigma\) commutes with right translations
  (`kpComplexIntertwiningIntegral_rightTranslation`). It is additive where the integrals converge
  and homogeneous (`kpComplexIntertwiningIntegral_add`, `kpComplexIntertwiningIntegral_smul`).
- Assume the convergence statement `KPComplexIntertwiningConvergenceStatement`. Then on
  `kpComplexIntertwiningRegion σ`, \(I_\sigma\) carries \(U(r)\)-finite functions of the principal
  series of \((k,s)\) to \(U(r)\)-finite functions of the principal series of
  \((k\circ\sigma^{-1},s\circ\sigma^{-1})\) (`kpComplexIntertwiningIntegral_mem_kFinite`). The
  span of the translates of \(I_\sigma f\) by \(U(r)\) is contained in the image under
  \(I_\sigma\) of the finite-dimensional span of the translates of \(f\).

## Regions and the factor for length-additive products

Let \(w_1w_2\) be length-additive, and suppose \(s\) lies in `kpComplexIntertwiningRegion (w₁ * w₂)`.
Then \(s\) lies in the region of \(w_2\), and \(s\circ w_2^{-1}\) lies in the region of \(w_1\)
(`mem_kpComplexIntertwiningRegion_of_mul`). This rests on the decomposition of the inversion set
of \((w_1w_2)^{-1}\): it is the disjoint union of that of \(w_2^{-1}\) and the image under
\(w_2^{-1}\) of that of \(w_1^{-1}\) (`Langlands.GeneralLinear.isInversionRoot_mul_iff`). The same
decomposition gives the multiplicativity of the factor (`kpComplexJacquetFactor_mul`):
\[
c(w_1w_2,k,s)=c(w_1,k\circ w_2^{-1},s\circ w_2^{-1})\,c(w_2,k,s).
\]
For this, the factor is written as a product over the pairs \((i,j)\), \(i<j\),
\(\sigma(j)<\sigma(i)\) (`kpComplexInversionPairs`), of the factor of one root
`kpComplexJacquetRootFactor` (`kpComplexJacquetFactor_eq`).

## Holomorphy of the factor

The factor of one root is
\((-1)^a\varepsilon^{-1}\,\pi\Gamma_{\mathbb C}(z+|a-b|/2)\,/\,(\pi\Gamma_{\mathbb C}(1-z+|b-a|/2))\).
It is holomorphic on \(\operatorname{Re}z>0\) (`differentiableAt_kpComplexJacquetRootFactor`):
\(\Gamma_{\mathbb C}\) is holomorphic on the right half-plane (`differentiableAt_Gammaℂ`), and
\(1/\Gamma_{\mathbb C}\) is entire. Hence `kpComplexJacquetFactor σ k` is holomorphic on
`kpComplexIntertwiningRegion σ` (`differentiableOn_kpComplexJacquetFactor`).

## Simple reflections

Every permutation \(\sigma\neq1\) is \(\tau\sigma'\) with \(\tau=(i\ i{+}1)\), \(\sigma'\) shorter
than \(\sigma\), and the lengths adding (`exists_simpleReflection_mul`). This is the descent
`Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent` of \(\sigma^{-1}\), together
with the change of the inversion count under a simple reflection.
