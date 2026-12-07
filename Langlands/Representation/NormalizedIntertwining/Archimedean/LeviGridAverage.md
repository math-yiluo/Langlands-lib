# Grid averages over the compact Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGridAverage`.

Let `B` be a block shape of `N` with block Levi `M = ∏_i GL_{N_i}(F)` (`F = ℝ` or `ℂ`), and let
`K_M = ∏_i K_{N_i}` be the product of the unitary compact subgroups of the blocks. A point `k` of
`K_M` gives the point `compactLeviPoint B k = (k_i)_i` of `M`. Fix finite sets
`S_i ⊆ GL_{N_i}(F)`, functions `ẽ_{i,x}` on `GL_{N_i}(F)` (`x ∈ GL_{N_i}(F)`) and a measure `μ`
on `K_M`. For a function `ψ` on `M` the module defines

- `gridIntegrand S ẽ ψ m k = ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i ẽ_{i,p_i}(m_i k_i)`,
- `gridAverage S ẽ μ ψ m = ∫_{K_M} gridIntegrand S ẽ ψ m k dμ(k)`.

This is internal machinery for the surjectivity half of parabolic induction of distributional
quotients: there `ψ` is the slice at a point of `K` of an induced function, the `ẽ_{i,x}` are
`K`-finite principal-series lifts of interpolating functions of the blocks, and `μ` is a Haar
probability measure on `K_M`. The averaging over `K_M` makes the construction compatible with the
ambiguity `ι(m) κ = ι(m k₀)(ι(k₀)⁻¹ κ)` of the decomposition `G = P K`.

## Main statements

- `gridAverage_mul_compact`: for a left-invariant measure,
  `gridAverage(m ↦ ψ(m k₀))(m) = gridAverage(ψ)(m k₀)` for every `k₀ ∈ K_M`.
- `gridAverage_diagonal_unipotent_mul χ het`: if every `ẽ_{i,x}` lies in the principal series
  `principalSeries F N_i (χ i)`, then for diagonal `a_i`, upper unipotent `u_i` and `m ∈ M`,
  `gridAverage(ψ)((diag(a_i) u_i m_i)_i) = (∏_i principalSeriesCharacter F N_i (χ i) (a_i)) ·
  gridAverage(ψ)(m)`.
- `gridIntegrand_add`, `gridIntegrand_smul`, `gridAverage_add` (for integrable integrands) and
  `gridAverage_smul`: the integrand and the grid average are linear in `ψ`.
- `gridIntegrand_eq_sum` and `gridAverage_eq_sum`: suppose finite sets `S'_i` and functions
  `ε_{i,z}` satisfy `ẽ_{i,x}(y k) = ∑_{z ∈ S'_i} ẽ_{i,x}(z k) ε_{i,z}(y)` for `x ∈ S_i` and
  `k ∈ K_{N_i}` (hypothesis `hexp`). Then
  `gridIntegrand(ψ)(m)(k) = ∑_{q ∈ ∏_i S'_i} gridIntegrand(ψ)(q)(k) ∏_i ε_{i,q_i}(m_i)`, and, if the
  integrands are integrable,
  `gridAverage(ψ)(m) = ∑_{q ∈ ∏_i S'_i} gridAverage(ψ)(q) ∏_i ε_{i,q_i}(m_i)`.
- `sum_gridAverage_mul_eq`: let `μ` be a probability measure and suppose that functions `e_{i,x}`
  and `Tε_{i,z}` satisfy `∑_{z ∈ S'_i} ẽ_{i,x}(z k) Tε_{i,z}(y) = e_{i,x}(y k)` for `x ∈ S_i`
  (hypothesis `hT`),
  and that for every `k ∈ K_M` the function `y ↦ ψ(y k⁻¹)` is interpolated on the grid `∏_i S_i`:
  `ψ(y k⁻¹) = ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i e_{i,p_i}(y_i)` (hypothesis `hψ`). If the integrands are
  integrable, then `∑_{q ∈ ∏_i S'_i} gridAverage(ψ)(q) ∏_i Tε_{i,q_i}(m_i) = ψ(m)`.
  In the application `Tε_{i,z}` is the transform of `ε_{i,z}` and `e_{i,x}` the transform of
  `ẽ_{i,x}`, so that `hT` expresses that the transform is linear and commutes with right
  translation.
- `continuous_gridIntegrand` and `integrable_gridIntegrand`: for continuous `ψ` and `ẽ_{i,x}` the
  integrand is continuous in `k`, hence integrable for a finite measure (`K_M` is compact).

## Proofs

`gridAverage_mul_compact`: left invariance gives `∫ H(k) dμ = ∫ H(k₀ k) dμ`
(`integral_mul_left_eq_self`) for the integrand `H(k) = ∑_p ψ(p k⁻¹ k₀) ∏_i ẽ_{i,p_i}(m_i k_i)` of
the left side. Since `(k₀ k)⁻¹ k₀ = k⁻¹` and `m_i (k₀ k)_i = (m k₀)_i k_i`, `H(k₀ k)` is the integrand
of the right side.

`gridAverage_diagonal_unipotent_mul`: pointwise in `k`, each factor satisfies
`ẽ_{i,p_i}(diag(a_i) u_i m_i k_i) = principalSeriesCharacter(a_i) ẽ_{i,p_i}(m_i k_i)` by the
definition of the principal series. The product of these constants comes out of the product, the
sum and the integral (`integral_const_mul`).

Linearity: the integrand is linear in `ψ` term by term; the integral is additive for integrable
functions (`integral_add`) and homogeneous (`integral_const_mul`).

`gridIntegrand_eq_sum`: every grid point `p ∈ ∏_i S_i` has `p_i ∈ S_i`, so `hexp` applies; substitute it in each factor, expand the product of sums over the grid
`∏_i S'_i` (`Finset.prod_univ_sum`) and exchange the two finite sums.
`gridAverage_eq_sum` integrates this identity term by term (`integral_finsetSum`,
`integral_mul_const`).

`sum_gridAverage_mul_eq`: moving the finite sum into the integral, it suffices to show that
pointwise in `k`, `∑_q gridIntegrand(ψ)(q)(k) ∏_i Tε_{i,q_i}(m_i) = ψ(m)`. Exchange the sums over
`q` and `p` and collapse the sum over `q` into a product of sums (`Finset.prod_univ_sum` backwards);
by `hT` this product is `∏_i e_{i,p_i}(m_i k_i)`. The remaining sum is
`∑_p ψ(p k⁻¹) ∏_i e_{i,p_i}((m k)_i) = ψ((m k) k⁻¹) = ψ(m)` by `hψ` at `y = m k`. The integral of
the constant `ψ(m)` against a probability measure is `ψ(m)`.

`continuous_gridIntegrand`: `k ↦ (k_i)_i` is continuous into `M`, inversion and multiplication are
continuous, and finite sums and products of continuous functions are continuous.
`integrable_gridIntegrand`: a continuous function on the compact space `K_M` (compact and second
countable factors) is integrable for a finite measure.
