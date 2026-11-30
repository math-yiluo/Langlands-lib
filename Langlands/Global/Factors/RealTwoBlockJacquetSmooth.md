# Smoothness of the two-block section

Module `Langlands.Global.Factors.RealTwoBlockJacquetSmooth`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Its main result is `contMDiff_twoBlockSection`: for a compact profile `φ` of parity
`blockCat p₁ p₂`, the section `twoBlockSection a p₁ p₂ z₁ z₂ φ` of `RealTwoBlockJacquetSection` is
smooth on `GL_(r+t+2)(ℝ)` for `Archimedean.matrixModel`.

## Smooth Iwasawa coordinates

- `kpart_val_eq_signedOrthogonal`: on invertible matrices the orthogonal Iwasawa factor is
  `PrincipalSeriesExtension.signedOrthogonal`, the Gram–Schmidt orthogonal factor normalized so that
  the triangular factor has positive diagonal. `bpart_val_eq`: `bpart g = g · signedOrthogonal(g)ᵀ`.
- `contDiffAt_signedOrthogonal_entry`, `contDiffAt_bpartMatrix_entry`: these entries are smooth
  functions on the open set of invertible matrices (`RealSignedOrthogonalDifferential`).
  `contMDiff_mul_complex`: products of smooth complex functions on `GL_n(ℝ)` are smooth.
- `contMDiff_profile_kpart`: for a continuous `φ` on `O(n)` with finite-dimensional span of right
  translates and any `c ∈ O(n)`, the function `g ↦ φ(c · kpart g)` is smooth. Such a function of `k`
  is a polynomial in the matrix entries of `k`
  (`OrthogonalFinitePolynomial.exists_mvPolynomial_of_finiteDimensional_span`), and the entries of
  `kpart g` are smooth.
- `block₀`, `block₁`, `leviOf_zero_val`, `leviOf_one_val`, `contDiffAt_block₀/₁`,
  `contMDiff_leviOf_zero/one`: the two blocks of `leviOf g` are smooth functions of `g`. A smooth
  function of a block therefore gives a smooth function of `g`; the extension from the units uses
  `PrincipalSeriesStability.unitsExtension`.
- `contMDiff_sqrt_absDet_pow`, `contMDiff_sqrt_absDet_pow_inv`, `sqrt_leviModulus`,
  `contMDiff_sqrt_leviModulus`: `g ↦ √δ_P(leviOf g)` is smooth.
- `contMDiff_leviMap_leviOf`: for a Levi profile `w`, `g ↦ leviMap(w)(leviOf g)` is smooth. It is a
  finite sum of products of smooth block coefficients (`leviMap_eq_sum`, `contMDiff_blockMap`).

## The section

`contMDiff_twoBlockSection`: the profiles `profileSlice φ k`, `k ∈ O(N)`, span a finite-dimensional
space of Levi profiles. By `finiteSubspaceInterpolation` there are points `y_j` and Levi profiles `w_j`
with `profileSlice φ k = Σ_j φ(diag(y_j) k) w_j` for every `k`. Hence the section is
`√δ_P(leviOf g) · Σ_j φ(diag(y_j) · kpart g) · leviMap(w_j)(leviOf g)`, a finite sum of products of
smooth functions of `g`.

The content is internal to the formalization of the local two-block Jacquet integral.
