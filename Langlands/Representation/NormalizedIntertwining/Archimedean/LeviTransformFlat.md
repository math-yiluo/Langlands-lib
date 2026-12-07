# Linearity, equivariance and flatness of the Levi product transform

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field) and `B` a block shape of `N` with `m` blocks. The Levi
product transform (`leviDistributionTransform B D c ν`, module `LeviTransformExchange`) is built
from, for each block `i`, finitely many words `D i j` in `𝔤𝔩_{n_i}(F)`, coefficients `c i j ∈ ℂ` and
measures `ν i j` on the compact group `K_{n_i}` (`O(n_i)` or `U(n_i)`). It sends a function `f` on
`GL_N(F)` to

`Q f (g) = ∑_j (∏_i c_{i, j_i}) ∫_{∏_i K_{n_i}} R(D_j)(R(g) f)(k) d(⊗_i ν_{i, j_i})(k)`,

where the sum runs over the choices `j = (j_i)_i`, `D_j` is the block Levi word
`leviWord B (i ↦ D i j_i)` (module `LeviWordReorder`), `R(g)` is right translation, `R(D_j)` the
iterated right derivative along `D_j`, and `k` is placed block-diagonally. This module records the
algebraic properties of `Q` used to turn it into a map between principal-series spaces.

## Main statements

- `leviPower_unitaryCompact B t k`: the character `m ↦ ∏_i |det m_i|_F^{t_i}` (`leviPower`) is
  `1` on block-diagonal elements of `∏_i K_{n_i}`.
- For a flat weight `h : FlatWeight F B` (module `PrincipalSeriesFlatSection`), with weights
  `h_t = exp(∑_i t_i L_i)` and multiplication operators `h.flat t f = h_t · f`:
  - `toFun_add`, `toFun_zero`: `h_{s+t} = h_s h_t` and `h_0 = 1`;
  - `apply_compactLevi_mul`: `h_t(y g) = h_t(g)` for `y` in the compact block Levi
    (`compactLevi F B`, module `LeviCurve`);
  - `smooth_flat`: `h_t f` is smooth when `f` is;
  - `flat_flat`, `flat_zero`: `h_s (h_t f) = h_{s+t} f` and `h_0 f = f`.
- `smooth_const_mul`: constant multiples of smooth functions are smooth.
- `compactSpace_unitaryCompact n`: `K_n` is a compact space.
- `integrable_leviIntegrand B ν hν Xs hf g`: for finite measures `ν i` on `K_{n_i}`, a smooth `f`,
  a word `Xs` and `g ∈ GL_N(F)`, the function `k ↦ R(Xs)(R(g) f)(k)` on `∏_i K_{n_i}` is
  integrable for the product measure.
- `leviDistributionTransform_add hν hf₁ hf₂` and `leviDistributionTransform_smul a hf`: for finite
  measures, `Q` is additive and homogeneous on smooth functions.
- `leviDistributionTransform_rightTranslation y f`: `Q (R(y) f) = R(y) (Q f)` for every function
  `f`.
- `leviDistributionTransform_flat hD h t hf`: if every letter of every word `D i j` is
  skew-Hermitian (`Xᴴ = -X`), then `Q (h_t f) = h_t · Q f` for smooth `f`.

## Proofs

`leviPower_unitaryCompact`: elements of `K_n` have `|det|_F = 1`
(`normalizedDeterminantAbs_eq_one`). `apply_compactLevi_mul` then follows from the
left-Levi equivariance of a flat weight (`apply_mul_left_levi`). The identities for `h_t` are
`exp(a + b) = exp a exp b`. Smoothness of products comes from smoothness of multiplication on `ℂ`.

`integrable_leviIntegrand`: the integrand is continuous on the compact space `∏_i K_{n_i}`
(continuity of `(g, y) ↦ R(Xs)(R(g) f)(y)`, `continuous_iteratedRightDerivative_rightTranslation`),
hence integrable for a finite measure.

`leviDistributionTransform_add`, `_smul`: right translation is linear, iterated right derivatives
are additive and homogeneous on smooth functions (`iteratedRightDerivative_add`,
`iteratedRightDerivative_smul`), and the integrals are split by `integral_add` (using
`integrable_leviIntegrand`) and `integral_const_mul`.

`leviDistributionTransform_rightTranslation`: `R(g) R(y) f = R(g y) f`, so both sides are the same
sum of integrals.

`leviDistributionTransform_flat`: fix `g`. On the compact block Levi, `R(g)(h_t f)` agrees with
the constant multiple `h_t(g) · R(g) f` by `apply_compactLevi_mul`. The letters of the words
`D_j` are skew-Hermitian, so they lie in the directions tangent to the compact block Levi
(`mem_compactLeviDirections_of_mem_leviWord`). Iterated derivatives along such directions at
points of the compact block Levi depend only on the restriction of the function to it
(`iteratedRightDerivative_eqOn_compactLevi`, module `LeviCurve`). Hence
`R(D_j)(R(g)(h_t f))(k) = h_t(g) R(D_j)(R(g) f)(k)` for `k ∈ ∏_i K_{n_i}`, and the constant
`h_t(g)` comes out of the integrals and the sum.
