# Entire continuation of the Jacquet integral from a uniform seminorm bound

The module proves

`kpComplexJacquetEntireContinuation_of_seminormBound :
  KPComplexJacquetContinuationSeminormBoundStatement → KPComplexJacquetEntireContinuationStatement`.

For every flat family `F` of the principal series of `GL_r(ℂ)` (`IsKPComplexFlatFamily k F`), the
Jacquet integral `s ↦ kpComplexCoordinateJacquetIntegral (F s)` at the dominant parameters is the
restriction of an entire function on `ℂ^r`, provided the following bound holds for the `U(r)`-finite
flat families: for every compact set `C` of parameters there are finitely many words `D` of
skew-Hermitian matrices and a constant `M` such that every entire continuation `c` of the Jacquet
integral of such a family satisfies `|c(s)| ≤ M · B` on `C` whenever the iterated right
derivatives `R_D F(0)` are bounded by `B` on `U(r)`. The bound is the content of
`KPComplexJacquetContinuationSeminormBoundStatement`; it is a hypothesis of the theorem here. The
module `KPComplexJacquetContinuationSeminormBound` proves it, and the module
`KPComplexJacquetEntireContinuationProof` combines the two.

The argument is the usual passage from `K`-finite to smooth vectors by continuity: the
continuation is known for compact-finite families
(`Langlands.Global.RankinSelbergGlobal.ComplexJacquetContinuation.complexJacquetUniformContinuation`),
a smooth flat family is approximated by compact-finite flat families in the seminorms of the
bound, and the bound makes the continuations converge locally uniformly.

## Holomorphy of locally uniform limits

`differentiableOn_of_tendstoLocallyUniformlyOn_pi`: a locally uniform limit of holomorphic
functions on an open subset of `ℂ^n` is holomorphic. The proof is by induction on `n`: holomorphy
in the first variable is the one-variable theorem
(`TendstoLocallyUniformlyOn.differentiableOn`), holomorphy in the remaining variables is the
induction hypothesis, and separate holomorphy gives joint holomorphy by Hartogs' theorem
(`Langlands.Analysis.SeveralComplex.differentiableOn_prod_of_separately`).

## The Jacquet integral at dominant parameters

These statements are for `GL_{r+1}(ℂ)` and a dominant parameter `s`, where the Jacquet integral
converges absolutely. They use the identity
`kpComplexCoordinateJacquetIntegral_eq_openCellIntegral` of the module
`KPComplexJacquetOpenCellBridge` with the open-cell integral.

- `radialChar_isPhasePower`: the positive characters `z ↦ |z|_ℂ^{tₗ}` are phase powers with
  exponents `tₗ`.
- `kpComplexCoordinateJacquetIntegral_sub`: the Jacquet integral is additive on the principal
  series of `(k, s)`, since both open-cell integrands are integrable
  (`integrable_openCellIntegrand_of_borelCovariance` from `KPComplexJacquetOpenCellBridge`).
- `jacquetMajorantIntegral s` is the integral over the open cell of the spherical majorant with
  the real exponents `Re sᵢ`, and `norm_kpComplexCoordinateJacquetIntegral_le` bounds the Jacquet
  integral of `f` by `sup_{U(r+1)} |f|` times this integral
  (`norm_mul_le_sphericalMajorant`).

## Profiles of flat families

- `principalSeries_phaseMatrix_mul`: the restriction to `U(n)` of a vector of the principal series
  of `(k, p)` satisfies `f(t κ) = ∏ᵢ tᵢ^{kᵢ} f(κ)` for the diagonal phase matrices `t`.
- `integral_sub_mul_eq_leftConvolution_sub`: `∫ (w₁ − w₂)(y) u(y⁻¹x) dμ(y)` is the difference of the
  two left convolutions at `x`.

## The reduction

`kpComplexJacquetApproximation_succ` treats `GL_{r+1}(ℂ)`. Let `F` be a flat family, `Φ` the
common restriction of the `F s` to `U(r+1)`, and `μ` the normalized Haar measure on `U(r+1)`.

1. *Approximation.* Let `w_t` be the normalized polynomial peaks of `UnitaryNormalizedPeaks` at
   the index `t + 1`, and `ψ_t = w_t * Φ` (left convolution). By
   `isCompactProfile_leftConvolution` each `ψ_t` is a compact-finite profile with the weights `k`,
   so `G_t(s) = standardSection s ψ_t` is a `U(r+1)`-finite flat family, and
   `complexJacquetUniformContinuation` gives an entire function `c_t` equal to the Jacquet
   integral of `G_t(s)` at the dominant parameters.
2. *Cauchy property.* Fix a compact set `K` and take the words `S` and the constant `M` of the
   seminorm bound. The family `G_t − G_{t'}` is flat and `U(r+1)`-finite, and `c_t − c_{t'}`
   continues its Jacquet integral (additivity at dominant parameters). On `U(r+1)`,
   `G_t(0) − G_{t'}(0) = (w_t − w_{t'}) * F(0)`, so by `iteratedRightDerivative_eq_integral` its
   right derivative along a word `D ∈ S` is `w_t * u_D − w_{t'} * u_D` with `u_D = R_D F(0)`
   restricted to `U(r+1)`. Hence the bound gives
   `|c_t(s) − c_{t'}(s)| ≤ M (e_t + e_{t'})` on `K`, where
   `e_t = ∑_{D ∈ S} ‖w_t * u_D − u_D‖_∞`, and `e_t → 0` by `tendsto_leftConvolution`. So `(c_t)` is
   uniformly Cauchy on every compact set.
3. *Limit.* The pointwise limit `c` exists by completeness of `ℂ`, the convergence is uniform on
   compact sets, hence locally uniform on `ℂ^{r+1}`, and `c` is entire by
   `differentiableOn_of_tendstoLocallyUniformlyOn_pi`.
4. *Identification.* At a dominant `s`, `c_t(s) − J(F(s)) = J(G_t(s) − F(s))`, and on `U(r+1)`
   the function `G_t(s) − F(s)` is `ψ_t − Φ`. By `norm_kpComplexCoordinateJacquetIntegral_le`,
   `|c_t(s) − J(F(s))| ≤ ‖w_t * Φ − Φ‖_∞ · jacquetMajorantIntegral s → 0`. So `c(s) = J(F(s))`.

`kpComplexJacquetEntireContinuation_of_seminormBound` handles `r = 0` directly: `ℂ^0` is a
point, so the Jacquet integral itself is entire. For `r + 1` it applies the previous theorem.

## Compatibility with right averages

`KPComplexJacquetApproximation k F` records the approximating sequence itself.
The normalized peaks $w_t$ approximate evaluation at the identity on every
continuous function on the unitary group. This follows by evaluating the
uniform convolution convergence at $1$ and using the right-average formula.
The standard sections $H_t$ of the convolved profiles satisfy
\[
H_t(s)(x)=\int_{U(r+1)} w_t(y) F(s)(xy)\,d\mu(y)
\]
for normalized Haar measure $\mu$. To extend the profile identity to $x$,
write $x$ as diagonal times upper unipotent times unitary. The principal
series character is independent of $y$ and comes outside the integral.
Flatness identifies the resulting unitary values with the profile at zero.
Thus the same compact averages approximate the entire Jacquet values at
every parameter. `kpComplexJacquetEntireContinuation_succ` retains just the
limiting entire function and its agreement with the integral.
