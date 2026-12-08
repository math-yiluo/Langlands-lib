# The right derivative on the open cell

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). For `f` in the principal series of
`kpComplexCharacterFamily k s`, this module expresses the open-cell picture `nPic (R(X) f)` of the
right derivative `R(X) f = rightDerivative (matrixModel ℂ r) X f` through `nPic f` and its
derivative.

## Left derivatives along upper triangular directions

`charDeriv k s U = ∑_i (2 Re(U_ii) (s_i + (r - 1)/2 - i) + i k_i Im(U_ii))` is the derivative at the
identity, along the upper triangular matrix `U`, of the character `a ↦ ∏ χ_i(a_i) |a_i|²^{ρ_i}` of
the Borel subgroup (with `χ_i = kpComplexCharacter k_i s_i` and the half-sum shift
`ρ_i = (r - 1)/2 - i` included in `principalSeriesCharacter`).

- `kpComplexCharacter_exp` and `principalSeriesCharacter_expUnits` evaluate the characters on the
  diagonal curve `t ↦ diag(exp(t d_i))` (`diagCurve`, with derivative `hasDerivAt_diagCurve`).
- `fderiv_diagonal_mul`: `D(unitsExtension f)(g)[diag(d) g] = charDeriv k s (diag d) · f g`, from the
  covariance of `f` along the diagonal curve.
- `fderiv_strictUpper_mul`: the derivative along `N g` vanishes for strictly upper triangular `N`,
  since `f` is invariant under `(1 + tN) g`.
- `fderiv_upper_mul_eq`: for upper triangular `U`,
  `D(unitsExtension f)(g)[U g] = charDeriv k s U · f g`.

## The first-order formula

Write `n = unipMat x` and `n⁻¹ = nInvMat x` (`unipMat_mul_nInvMat`, `nInvMat_mul_unipMat`), and let
`M = conjMat X x = n X n⁻¹`. Split `M` into its strictly upper part `suPart M` and the rest.

- `vMat X x = suPart(M) · n` is strictly upper triangular (`vMat_strictUpper`); its coordinates
  `coordsOf (vMat X x)` form the vector field of the formula.
- `upperMat X x = w₀ (M - suPart M) w₀` is upper triangular (`upperMat_upper`; `upperMat_apply`
  gives its entries), because `w₀` reverses rows and columns.

`nPic_rightDerivative`: for `f` in the principal series,

`nPic (R(X) f) x = charDeriv k s (upperMat X x) · nPic f x + D(nPic f)(x)[coordsOf (vMat X x)]`.

Proof: `R(X) f (w₀ n) = D(unitsExtension f)(w₀ n)[w₀ n X]` (Library
`rightDerivative_eq_fderiv`), and `w₀ n X = w₀ M n = (w₀ (M - suPart M) w₀) w₀ n + w₀ suPart(M) n`.
The first term is a left derivative along an upper triangular matrix, given by
`fderiv_upper_mul_eq`; the second is `w₀ · matOf (coordsOf (vMat X x))`, which by
`fderiv_nPic_apply` is the derivative of `nPic f` along `coordsOf (vMat X x)`.
