# Linearity of the distribution transforms of one block

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.DistributionTransformLinear`.

For a finite family of lists `D j` of Lie algebra elements of `GL_n(F)` (`F = ℝ` or `ℂ`),
coefficients `c j ∈ ℂ` and measures `ν j` on the unitary compact subgroup `K = U_n(F)`, the
distribution transform of the module `PrincipalSeriesDistributionQuotient` is

`(T f)(g) = ∑_j c_j ∫_K (R(D_j)(R(g) f))(k) dν_j(k)`,

where `R(g)` is right translation by `g` and `R(D_j)` is the iterated right derivative along the
list `D_j`. This module records the elementary properties of `T` used when `T` is applied
blockwise to finite linear combinations of smooth functions.

## Main statements

- `contMDiff_rightTranslation hf g`: a right translate of a smooth function on `GL_n(F)` is smooth.
- `distributionTransform_rightTranslation D c ν y f`: `T(R(y) f) = R(y)(T f)` for every function
  `f` and every `y ∈ GL_n(F)`. No hypothesis on `f` or on the measures is needed.
- `integrable_distributionIntegrand μ Xs hf g`: for a finite measure `μ` on `K`, a list `Xs` and a
  smooth `f`, the function `k ↦ (R(Xs)(R(g) f))(k)` on `K` is `μ`-integrable.
- `distributionTransform_add D c ν hν hf₁ hf₂`: if every `ν j` is finite and `f₁`, `f₂` are smooth,
  then `T(f₁ + f₂) = T f₁ + T f₂`.
- `distributionTransform_smul D c ν hf a`: if `f` is smooth, then `T(a f) = a T f` for `a ∈ ℂ`.
- `distributionTransform_sum D c ν hν s a w hw`: if every `ν j` is finite and every `w q` is
  smooth, then `T(∑_{q ∈ s} a_q w_q) = ∑_{q ∈ s} a_q T w_q` for every finite set `s`.

## Proofs

`contMDiff_rightTranslation`: composition of `f` with the smooth map `x ↦ x g`.

`distributionTransform_rightTranslation`: `R(g)(R(y) f) = R(g y) f` because
`f(z g y) = f(z (g y))`, so both sides at `g` are the same sum.

`integrable_distributionIntegrand`: the function `(g, x) ↦ (R(Xs)(R(g) f))(x)` is continuous
(`continuous_iteratedRightDerivative_rightTranslation` of the module `RightDerivativeCalculus`). Its
restriction to `K` is a continuous function on a compact space, hence integrable for a finite
measure.

`distributionTransform_add`: `R(g)` is additive and the iterated right derivative is additive on
smooth functions (`iteratedRightDerivative_add`), so each integral splits by `integral_add`; the
two integrands are integrable by the previous statement.

`distributionTransform_smul`: in the same way with `iteratedRightDerivative_smul` and
`integral_const_mul`; no integrability is needed.

`distributionTransform_sum`: induction on `s`. The empty sum is the transform of the zero function,
which is `0` by homogeneity with `a = 0`. In the induction step the partial sum and `a_q w_q` are
smooth (finite sums of smooth functions and their composition with the real-linear map
`z ↦ a_q z`), and additivity and homogeneity apply.
