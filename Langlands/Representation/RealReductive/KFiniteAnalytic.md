# Matrix coefficients of vectors of the Harish-Chandra module are real analytic

Module: `Langlands.Representation.RealReductive.KFiniteAnalytic`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group, `π` a Fréchet
representation of `G` admissible for `K = R.maximalCompact`, and `(ρ, dπ)` a Harish-Chandra
module of `π` (`IsHarishChandraModuleOf`). The main result is

`analyticAt_matrixCoeff_exp`: for every vector `u` of the Harish-Chandra space, every
continuous linear functional `F` on `π.Space` and every `X ∈ 𝔤`, the function
`t ↦ F(π(exp tX) u)` is real analytic at `0`.

This is the part of Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 8.7,
printed pp. 210–211, that is needed for `AdmissibleFiniteVectorsSmoothStatement`. Knapp's
theorem is for a linear connected reductive group and an admissible representation on a
Hilbert space (`K` unitary, finite `K`-type multiplicities). It states that
`g ↦ (π(g) u, v)` is real analytic on `G` for `u` `K`-finite and `v` arbitrary. His proof takes
`u` in a single `K`-type `S_τ`, finite-dimensional by admissibility, and derives a polynomial
in the Casimir operator `Ω` vanishing on `S_τ` ((8.11)). With the scalar action of `Ω_K` on
`S_τ` this gives an elliptic operator built from `Ω − 2Ω_K = ∑ Xᵢ² + ∑ Yᵢ²` that annihilates
the matrix coefficient. Here the elliptic operator is the Laplacian `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²` of
`Langlands.Representation.RealReductive.KFiniteLaplacian`, the sum of squares over an
basis of `𝔤` orthonormal for the trace form `lieTraceForm`. It annihilates `u` through a nonzero polynomial
(`exists_poly_laplacian`), obtained from admissibility by Cayley–Hamilton on a
finite-dimensional space of `K`-intertwiners. Analyticity is proved along one-parameter
subgroups `t ↦ exp(tX)`, which is what the application needs, and `G` need not be connected. The analytic input is the elliptic regularity theorem
`Langlands.Analysis.analyticOnNhd_of_squareSum_polynomial` of
`Langlands.Analysis.VectorFieldWordAnalyticity`: a smooth function `G []` on an open set,
together with functions `G w` obtained from it by differentiating along real analytic,
pointwise spanning vector fields `Vᵢ` in the order of the word `w`, that satisfies a relation
`∑_{j ≤ m} c_j ∑_{|i| = j} G(squareWord i) = 0` with `c_m ≠ 0` (a polynomial in
`∑ᵢ Vᵢ²`) is real analytic.

## Derivatives (section before `Euclidean`)

- `hasLieDerivativeFrechet_dπ`: on the Harish-Chandra space, `dπ(1 ⊗ X) v` is the Lie
  derivative of `v` along `X` (`HasLieDerivativeFrechet`: the derivative at `0` of
  `t ↦ π(exp tX) v`).
- `dπ_one_tmul_sum`: `dπ(1 ⊗ ∑ₐ cₐ Yₐ) = ∑ₐ cₐ dπ(1 ⊗ Yₐ)` for real `cₐ`.
- `chartWordFun R π dπ Y F u w s = F(π(P(s)) dπ(Y_{w₀}) ⋯ dπ(Y_{w_{k-1}}) u)`, where
  `P(s) = exp(s₀ Y₀) ⋯ exp(s_{N-1} Y_{N-1})` is `productChart` of
  `Langlands.Representation.RealReductive.ProductExpChart`; `chartWordFun_cons`,
  `continuous_chartWordFun`.
- `hasDerivAt_chartWordFun`: for a basis `Y`, the `j`-th partial derivative of
  `chartWordFun … w` at `s` is `∑ₐ J_{aj}(s) · chartWordFun … (a :: w) s`, with `J` the
  analytic coefficients `chartCoeff`. This is `hasDerivAt_productChart_update` together with
  `Ad(B_j(s)⁻¹) Y_j = ∑ₐ J_{aj}(s) Yₐ`.
- `contDiff_chartWordFun`: every `chartWordFun` is `C^∞`, by `contDiff_of_hasDerivAt_update`
  of `Langlands.Analysis.ContinuousPartials` (the family indexed by words is closed under
  partial derivatives with smooth coefficients); `continuous_chartCoeff`;
  `hasFDerivAt_chartWordFun`: the total derivative.

## The elliptic equation in coordinates (section `Euclidean`)

Coordinates are taken in `EuclideanSpace ℝ (Fin N)`, as `VectorFieldWordAnalyticity`
requires.

- `chartJacobian Y s`: the linear map `v ↦ (a ↦ ∑ⱼ J_{aj}(s) vⱼ)`; `chartJacobian_apply`;
  `chartJacobian_zero` (`J(0) = 1`); `analyticAt_chartJacobian`, `continuous_chartJacobian`.
- `chartField Y i x = J(x)⁻¹ eᵢ` (with `Ring.inverse`), a real analytic vector field where
  `J(x)` is invertible (`analyticOnNhd_chartField`); `sum_smul_single`; `chartField_span`:
  there the fields `Vᵢ` span `ℝᴺ`; `chartJacobian_chartField`: `J(x) Vᵢ(x) = eᵢ`.
- `chartWordFun_cons_eq_fderiv`: where `J(x)` is invertible,
  `chartWordFun … (i :: w)` is the derivative of `chartWordFun … w` along `Vᵢ`. Since the
  partial derivatives are `∂ⱼ G_w = ∑ₐ J_{aj} G_{a :: w}`, the derivative along `J⁻¹ eᵢ` is
  `G_{i :: w}`.
- `sum_chartWordFun_squareWord`: applying `F ∘ π(P(s))` to the relation
  `∑ⱼ cⱼ Δʲ u = 0`, and expanding `Δʲ` into words (`sum_mul_self_pow_eq_sum_squareWord`),
  gives `∑ⱼ cⱼ ∑_{|i| = j} chartWordFun … (squareWord i) s = 0`.
- `analyticAt_chartWordFun_nil`: for a basis `Y` orthonormal for the trace form, `s ↦ F(π(P(s)) u)` is real
  analytic at `0`. The open set is `{x | J(x) invertible}`, which contains `0`, and
  `analyticOnNhd_of_squareSum_polynomial` applies with the relation from
  `exists_poly_laplacian`.

## One-parameter subgroups

`analyticAt_matrixCoeff_exp`: for `X ≠ 0` choose a basis `Y` orthonormal for the trace form with
`X = c Y_{i₀}` (`exists_basis_orthonormal_smul`). On the `i₀`-th coordinate axis `P` is
`t ↦ exp(t Y_{i₀})` (`productChart_update_zero`), so `t ↦ F(π(exp tX) u)` is the composite of
the function of `analyticAt_chartWordFun_nil` with the linear map `t ↦ t c e_{i₀}`. For `X = 0`
the function is constant.
