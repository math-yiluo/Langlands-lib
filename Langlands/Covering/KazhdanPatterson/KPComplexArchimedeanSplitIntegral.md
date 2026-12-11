# The complex factor of the Jacquet integral as a product of local integrals

Over a totally imaginary number field \(K\), let `D`, `hA`, `j` (with `hsec`), \(\sigma\) and a
family `xb` with `D.coverMap xb = σ(w₀)⁻¹` be as in `KPComplexJacquetIntegrandSplit`, and let
\(F_v\) be flat families of complex principal series sections with angular weights \(k_v\)
(`IsKPComplexFlatFamily (k v) (F v)`). Suppose the additive character \(\psi\) of \(\mathbb A_K\)
restricts at every complex place \(v\) to the standard character
\(e(z) = \exp(2\pi i (z + \bar z))\) of \(\mathbb C\) (`complexStandardCharacter`), after the
identification `ringEquivComplexOfIsComplex` of \(K_v\) with \(\mathbb C\) (hypothesis `hψ`).

The main result, `kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor`, says that for a Haar
measure \(\mu\) on \(\mathbb A_K\) for which \(\mathbb A_K / K\) has covolume one
(`IsCovolumeOneAdeleHaar μ`), every \(s = (s_v)\) and every \(\nu\),
\[
\int \texttt{kpArchimedeanJacquetFactor}\bigl(F(s)\bigr)(1_\infty Y)\;
\mathbf 1_{\mathcal O}(Y - 1_\infty Y)\, dY
= \bigl(c_K^{-1}\bigr)^{|N|} \prod_{v} J_v\bigl(F_v(s_v + \nu)\bigr),
\]
where the left side is `kpPlaceSetSplitIntegral μ S∞ … (Set.indicator (integralOutside W ∅) 1)`
(the product measure `Measure.pi fun _ => μ` on the coordinates \(Y\), indexed by
\(W\) = `permutationInversions r w₀⁻¹`), \(\mathbf 1_{\mathcal O}\) is the indicator of the
coordinates integral at every finite place, \(F(s)\) is the tuple \(v \mapsto F_v(s_v)\), \(J_v\)
is `kpComplexCoordinateJacquetIntegral`, the Jacquet integral
\(\int_N \bar e(\sum_i n_{i,i+1})\, f(w_0^{-1} n)\, dn\) of Kazhdan and Patterson (§I.6, printed
pp. 104–105) in the coordinates of \(N\) with the measures \(|dz \wedge d\bar z|\),
\(|N| = |W| = r(r-1)/2\), and \(c_K\) is `kpSelectedPlaceCovolume K`
\(= 2^{r_2} \cdot \mathrm{covol}(\mathcal O_K)\) for the lattice of integers in the mixed space.

Together with `kpJacquetIntegral_mul_kpPlaceSetSplitIntegral_comm` (with \(c = \mathbf
1_{\mathcal O}\)) this separates the complex Jacquet integrals from the Whittaker coefficient of a
section \(f = f_{\mathrm f} \otimes \bigotimes_{v\mid\infty} f_v\), as in Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122, before Corollary II.2.4. The
statements are internal steps, not literature statements.

## Definitions

- `kpRevInversionRootEquiv r`: the bijection between the inversion roots of \(w_0\)
  (`InversionRoot Fin.revPerm`, the coordinates of the local Jacquet integral) and \(W\).
- `kpComplexInversionCoordinates Y v`: the complex numbers \((Y_q)_v\), \(q\) running over the
  inversion roots of \(w_0\), at the complex place \(v\).

## Results

- `integral_pi_pi_prod_column` (Fubini): for a \(\sigma\)-finite measure \(m\),
  \(\int \prod_{j} g_j\bigl((y_{ij})_i\bigr)\, d(m^{a \times b})(y) =
  \prod_j \int g_j\, d m^{a}\).
- `simpleRootEntrySum_weylInversionMatrix_eq_sum`,
  `simpleRootEntrySum_weylInversionMatrix_eq_sum_inversionRoot`: the sum of the entries just above
  the diagonal of the matrix with coordinates \(X\) is the sum of the coordinates at the adjacent
  positions \((i, i+1)\).
- `addChar_map_finset_sum`: an additive character turns a finite sum into a product.
- `kpPlaceSetIdempotent_archimedean_mul`: \(1_\infty \cdot a\) is the sum of the archimedean
  components of \(a\), included in \(\mathbb A_K\).
- `kpArchimedeanCharacter_eq_prod` (assuming `hψ`): \(\overline\psi\) of the sum of the
  simple-root entries of \(1_\infty \cdot Y\) is the product over the complex places of
  \(\overline{e}\) of the corresponding sums of the complex coordinates.
- `kpComplexCoordinates_eq_permutation_inv`: the complex coordinates of `xb` are the inverse
  permutation matrix \(w_0^{-1}\) at every complex place.
- `kpComplexWeylUnipotent_eq_inversionCoordinates`: `kpComplexWeylUnipotent Y v` is the upper
  unitriangular complex matrix with inversion coordinates `kpComplexInversionCoordinates Y v`.
- `kpArchimedeanJacquetFactor_smul_eq_prod`: the complex factor at \(1_\infty \cdot Y\) equals
  \(\prod_v \texttt{kpComplexCoordinateJacquetIntegrand}(F_v(s_v + \nu))
  (\texttt{kpComplexInversionCoordinates}\ Y\ v)\).
- `continuous_kpComplexCoordinateJacquetIntegrand`,
  `measurable_kpComplexCoordinateJacquetIntegrand_comp`,
  `integral_kpComplexCoordinateJacquetIntegrand_comp`: for continuous \(f\) the local integrand is
  continuous, and reindexed along `kpRevInversionRootEquiv` it is measurable and has integral
  \(J_v(f)\).
- `sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff`: \(Y - 1_\infty Y\) is integral at the
  finite places exactly when \(Y\) is.
- `measurePreserving_kpSelectedPlaceMeasure_empty`: with no selected finite places, the
  selected-place measure is the image of the product of the measures \(|dz \wedge d\bar z|\) over
  the complex places.
- `kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor`: the formula above.

## Proofs

For `kpArchimedeanJacquetFactor_smul_eq_prod`: by `kpComplexWeylUnipotent_smul` and the two
lemmas on complex coordinates, the matrix at \(v\) is \(w_0^{-1} n(x_v)\) with
\(x_v = \texttt{kpComplexInversionCoordinates}\ Y\ v\). `borelIwasawaHeightCharacter_mul_prod_flat`
turns \(h_\nu \prod_v F_v(s_v)\) into \(\prod_v F_v(s_v + \nu)\), and
`kpArchimedeanCharacter_eq_prod` splits the character over the places
(`Finset.prod_mul_distrib`).

For the main formula: by the pointwise formula and
`sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff`, the integrand is the indicator of the
integral coordinates times a function \(\Phi\) of the complex coordinates, so the left side is
\(\int_{\mathcal O} \Phi\) (`integral_indicator`). `kpSetIntegralSelectedPlaceProductHaar` with the
empty set of selected finite places rewrites this integral as \(c_K^{-|W|}\) times an integral
against the product over \(W\) of the selected-place measure, which by
`measurePreserving_kpSelectedPlaceMeasure_empty` and `measurePreserving_pi` is the image of the
product of the measures \(|dz \wedge d\bar z|\) indexed by \(W\) and the complex places
(`integral_map`). Fubini (`integral_pi_pi_prod_column`) separates the complex places, and
`integral_kpComplexCoordinateJacquetIntegrand_comp` identifies each factor with
\(J_v(F_v(s_v + \nu))\).
