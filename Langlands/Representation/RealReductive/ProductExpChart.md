# Products of one-parameter subgroups as coordinates on a linear real reductive group

Module: `Langlands.Representation.RealReductive.ProductExpChart`.

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with Lie algebra
`𝔤 = R.lieAlgebra` and a family `Y₀, …, Y_{n-1}` in `𝔤`, this module studies the map

`P(s) = exp(s₀ Y₀) ⋯ exp(s_{n-1} Y_{n-1})`, `s ∈ ℝⁿ`

(the "coordinates of the second kind" of Lie theory). Moving the `j`-th coordinate multiplies
`P(s)` on the right by a one-parameter subgroup of a conjugate of `Y_j`; this gives the partial
derivatives of matrix coefficients `s ↦ F(π(P(s)) v)` of a Fréchet representation `π`. These
facts are used by `Langlands.Representation.RealReductive.KFiniteAnalytic` to prove that
matrix coefficients of vectors of the Harish-Chandra module are real analytic along
one-parameter subgroups. The arguments are elementary and written for this module.

## General facts

- `FrechetRepresentation.isScalarTower_real`: the real scalars of `π.Space`, obtained by
  restriction of scalars, form a scalar tower `ℝ → ℂ → π.Space`. It is a theorem, used as a
  local instance where real and complex scalars meet.
- `analyticAt_list_prod`: a finite product, in list order, of real analytic functions into a
  normed algebra is real analytic.
- `exp_adjoint_eq g X : exp(Ad(g) X) = g exp(X) g⁻¹`, from `NormedSpace.exp_units_conj` in
  `𝔸`.
- `exp_add_smul X a b : exp((a + b) X) = exp(a X) exp(b X)`.

## The product map

- `chartFactors Y s`: the list `[exp(s₀ Y₀), …, exp(s_{n-1} Y_{n-1})]`; `productChart Y s` is
  its product `P(s)`; `chartTail Y s j` is the product `B_j(s)` of the factors after the
  `j`-th one.
- `productChart_eq_mul`: `P(s) = (factors before j) · exp(s_j Y_j) · B_j(s)`.
- `productChart_update_add`: replacing `s_j` by `s_j + ε` gives
  `P(s) · exp(ε · Ad(B_j(s)⁻¹) Y_j)`. This follows from `productChart_eq_mul`, `exp_add_smul`
  and `exp_adjoint_eq`, since the factors after `j` do not depend on `s_j`
  (`chartTail_update`).
- `productChart_zero`, `chartTail_zero`: `P(0) = 1` and `B_j(0) = 1`;
  `productChart_update_zero`: on the `j`-th coordinate axis, `P` is `t ↦ exp(t Y_j)`.
- `continuous_productChart`: `P` is continuous.
- `coe_toUnits_chartTail`: `B_j(s)` computed in `𝔸` as a product of exponentials
  `NormedSpace.exp(s_k Y_k)`.

## The coefficients `J`

For a basis `Y` of `𝔤`, `chartCoeff Y s j a` is the coordinate `J_{aj}(s)` of
`Ad(B_j(s)⁻¹) Y_j` in the basis `Y`, so that
`Ad(B_j(s)⁻¹) Y_j = ∑ₐ J_{aj}(s) Y_a` (`adjoint_chartTail_eq_sum`).

- `chartCoeff_zero`: `J(0)` is the identity matrix.
- `analyticAt_chartCoeff`: each `J_{aj}` is real analytic on `ℝⁿ`. It is the composite of a
  continuous linear functional on `𝔸` (a linear extension of the coordinate functional of `Y`
  from `𝔤`, continuous because `𝔸` is finite-dimensional) with
  `s ↦ B_j(s)⁻¹ Y_j B_j(s)`; `B_j` is analytic by `analyticAt_list_prod` and the analyticity of
  `NormedSpace.exp`, and inversion is analytic at units (`analyticAt_inverse`).

## Partial derivatives of matrix coefficients

`hasDerivAt_productChart_update`: let `F` be a continuous linear functional on `π.Space`. If `w`
is the derivative of `v` along `Ad(B_j(s)⁻¹) Y_j` (`HasLieDerivativeFrechet`), then the
derivative of `t ↦ F(π(P(s with s_j replaced by t)) v)` at `t = s_j` is `F(π(P(s)) w)`. By
`productChart_update_add` the difference quotient is the image under the continuous map
`F ∘ π(P(s))` of the difference quotient defining `w`.
