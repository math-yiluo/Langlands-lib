# Meromorphy of regularized orthant integrals with affine exponents

Module `Langlands.Analysis.Meromorphic.AffineDenominators`, namespace
`Langlands.Analysis.Meromorphic`.

The closed form of a regularized integral over the negative orthant,

`negativeOrthantRegularizedIntegral z R = ∑_k R_k ∏_i (−1)^{k_i} k_i! / z_i^{k_i + 1}`

(module `Langlands.Global.AdelicTruncatedEisensteinPairing`; `R = ∑_k R_k c^k` a polynomial), is
a rational function of `z` with poles on the coordinate hyperplanes. This module records that,
when the `z_i` are nonconstant affine functions of a parameter, it is a meromorphic function of
the parameter with singularities on the hyperplanes `z_i = 0`, in the sense of
`IsMeromorphicOn` (Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), §3.1, p. 192) and of `IsMeromorphicInCoordinatesOn`. This is the form of the hyperplane singularities of
Lapid's regularized integrals (Lapid 2011, §5.2, p.320). The statements are elementary and
internal to the Library.

## In `ℂⁿ` or a finite-dimensional normed space `E`

* `dense_setOf_affine_ne_zero`: for a nonzero complex linear form `ℓ` and a constant `b`, the set
  `{ℓ + b ≠ 0}` is dense. If `ℓ(v) + b = 0`, choose `w` with `ℓ(w) ≠ 0`; the points `v + t w`
  with small real `t > 0` lie in any neighbourhood of `v` and satisfy
  `ℓ(v + t w) + b = t ℓ(w) ≠ 0`.
* `isOpen_dense_setOf_affine_ne_zero`: for finitely many such pairs the common nonvanishing set
  is open and dense (a finite intersection of open dense sets; `dense_iInter_of_isOpen`).
* `isMeromorphicOn_orthantFactor_affine`: `s ↦ (−1)^m m! / (ℓ(s) + b)^{m+1}` is meromorphic with
  domain of holomorphy `{ℓ + b ≠ 0}`: it is holomorphic there (`hasDerivAt_orthantFactor`), and
  multiplied by the entire function `(ℓ + b)^{m+1}` it is constant.
* `isMeromorphicOn_negativeOrthantRegularizedIntegral_affine`: for nonzero forms `ℓ_i` and
  constants `b_i`, `s ↦ negativeOrthantRegularizedIntegral (ℓ_i(s) + b_i)_i R` is meromorphic with
  domain of holomorphy `{s | ℓ_i(s) + b_i ≠ 0 for all i}`. It is a finite sum of constant multiples
  of finite products of the previous functions (`IsMeromorphicOn.sum`, `isMeromorphicOn_prod`,
  `IsMeromorphicOn.restrict_domain`).

## In linear coordinates on a finite-dimensional complex vector space `X`

* `affineNonvanishing L c = {x | L_j(x) + c_j ≠ 0 for all j}`, for complex linear forms `L_j` on
  `X` and constants `c_j`.
* `isOpenDenseInCoordinates_affineNonvanishing`: if the index set is finite and every `L_j` is
  nonzero, this set is open and dense in every linear coordinate system.
* `isMeromorphicInCoordinatesOn_negativeOrthantRegularizedIntegral`: under the same hypotheses,
  `x ↦ negativeOrthantRegularizedIntegral (L_i(x) + c_i)_i R` is meromorphic in linear coordinates
  with domain of holomorphy `affineNonvanishing L c`.
* `differentiable_cexp_affine_comp`: `x ↦ exp(L(x) + c)` is entire in every linear coordinate
  system.

## Further tools

* `IsOpenDenseInCoordinates.iInter`: a finite intersection of sets that are open and dense in
  linear coordinates is open and dense in linear coordinates.
* `isMeromorphicInCoordinatesOn_cexp_mul_negativeOrthantRegularizedIntegral`: for complex-linear
  forms `L₀`, `L_i ≠ 0` and constants `c₀`, `a`, `c_i`,
  `x ↦ a e^{L₀(x) + c₀} negativeOrthantRegularizedIntegral (L_i(x) + c_i)_i R` is meromorphic in
  linear coordinates with domain of holomorphy `affineNonvanishing L c` (product of an entire
  function and the previous one).
* `evalAt v`: evaluation at a vector `v` of a real vector space `E`, as a complex-linear form on
  `Hom_ℝ(E, ℂ)`; `evalAt_ne_zero`: it is nonzero when `v ≠ 0` (a real linear form not vanishing at
  `v`, composed with `ℝ ⊆ ℂ`, has a nonzero value).
