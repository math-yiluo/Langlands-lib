# Lapid's Lemma 8 for families depending on a parameter

Module `Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitIntegral`. It works in the Euclidean
`(G, M)`-family model of `Langlands.LinearAlgebra.GMFamilies`: a finite root set `R` in a real
inner product space `E`, a Levi space `a`, the chambers `parabolics R a`, the functions
`theta a S`, `c_M` (`cM R a`), the relative space `𝔞_M^G = relativeSpace R a` and its
parametrization `dualParam R a` of the dual.

Lapid 2011, §7, Lemma 8 (in the Library: `Langlands.GMFamily.orthogonalSetLimit`, proving
`Langlands.GMFamily.OrthogonalSetLimitStatement`) bounds
`(2π)^{-dim 𝔞_M^G} ∫ c_M(e^{λ(Y_P)} d_P(λ)) dλ − d_{P₀}(0)` by `C (1 + t)^{-n}` times a finite
sum of Schwartz seminorms of the `d_P`. In §8, p.328, Lapid applies it to families
`d_P(x; λ)` depending on the spectral variables `x` of the wave packets and integrates over
`x`. This module proves that step.

Lapid's spectral variable \(\lambda\) is imaginary. The Lean statements use the real functional
\(\Lambda\) with \(\lambda=i\Lambda\), so the exponential written \(e^{\lambda(Y_P)}\) below is
\(e^{i\Lambda(Y_P)}\), that is, `exp (I * Λ (Y S))`.

## Results

- `isFamily_mul`: the pointwise product of two `(G, M)`-families is a `(G, M)`-family (the
  products are smooth, and both factors satisfy the wall relations).
- `hasTemperateGrowth_exp_imaginaryEval`: `Λ ↦ e^{iΛ(Y)}` has temperate growth (Mathlib's
  `Complex.hasTemperateGrowth_exp_mul_I` composed with the continuous linear map `Λ ↦ Λ(Y)`).
- `expMulSchwartz Y d`, with `expMulSchwartz_apply`: the Schwartz function
  `Λ ↦ e^{iΛ(Y)} d(Λ)` (Mathlib's `SchwartzMap.smulLeftCLM`).
- `integrable_cM_exp`: for a `(G, M)`-family `d` of Schwartz functions and a positive
  orthogonal set `Y`, the function `y ↦ c_M(e^{λ(Y_P)} d_P)(Λ_y)` on `𝔞_M^G` is integrable.
  Proof: the products `e^{λ(Y_P)} d_P` form a `(G, M)`-family (`isFamily_mul`,
  `isFamily_exp_of_orthogonal`), so Lapid's Corollary 3 in the form
  `Langlands.GMFamily.exists_schwartz_cM` gives a Schwartz function `F` equal to `c_M` of it off
  the walls. `F ∘ dualParam` is Schwartz on `𝔞_M^G`, hence integrable, and it agrees with the
  integrand almost everywhere (`ae_offWalls`, `theta_ne_zero_of_offWalls`).
- `measurable_cM_exp_dualParam`: for `D : X → Finset E → StrongDual ℝ a → ℂ` jointly
  continuous in `(x, Λ)`, the function `(x, y) ↦ c_M(e^{λ(Y_P)} D(x)_P)(Λ_y)` is measurable
  (a finite sum of products of continuous functions with inverses of continuous functions).
- `tendsto_integral_cM_exp`: let `X` be a finite-dimensional real normed space with a measure
  `μ` finite on compact sets, and let `D(x)_P(Λ)` be smooth with compact support in
  `(x, Λ)` and satisfy the wall relations for every `x`. Let `Y_j` be positive orthogonal sets
  with `⟪v, Y_{j,P}⟫ ≥ t_j ≥ 0` for every simple root `v` of every chamber `P`,
  `‖Y_{j,P}‖ ≤ κ (1 + t_j)` and `t_j → ∞`, and let `P₀` be a chamber. Then the functions
  `G_j(x) = (2π)^{-dim 𝔞_M^G} ∫_{𝔞_M^G} c_M(e^{λ(Y_{j,P})} D(x)_P)(Λ_y) dy` are
  `μ`-integrable and `∫ G_j dμ → ∫ D(x)_{P₀}(0) dμ(x)`.

## Proof of `tendsto_integral_cM_exp`

The sections `Λ ↦ D(x)_P(Λ)` are Schwartz functions (`Langlands.Analysis.sectionSchwartz`) and
form a `(G, M)`-family for each `x`. Lemma 8 with exponent `n = 1` and constant `κ` gives a
finite set `s` of seminorm indices and a constant `C`. By
`Langlands.Analysis.exists_seminorm_sectionSchwartz_le` the supremum over `s` of the seminorms
of each section is bounded by a constant independent of `x`; summing over the chambers gives a
constant `M`, so `‖G_j(x) − D(x)_{P₀}(0)‖ ≤ max(C, 0) (1 + t_j)^{-1} M` for all `x` and `j`.

Let `K` be the union over the chambers of the projections to `X` of the supports of
`(x, Λ) ↦ D(x)_P(Λ)`; it is compact, and for `x ∉ K` every `D(x)_P` vanishes, so `G_j(x) = 0`.
Hence `‖G_j‖` is dominated by the indicator of `K` times `B₀ + max(C, 0) M`, where `B₀` bounds
`|D(x)_{P₀}(0)|`; this function is integrable since `μ(K) < ∞`. Each `G_j` is
strongly measurable as a parametric integral of the measurable integrand of
`measurable_cM_exp_dualParam` (`StronglyMeasurable.integral_prod_right'`), hence integrable.
The pointwise bound gives `G_j(x) → D(x)_{P₀}(0)` for every `x`, and dominated convergence
(`tendsto_integral_of_dominated_convergence`) gives the limit of the integrals.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in *On
Certain L-Functions*, Clay Math. Proc. 13 (2011), §7, Corollary 3 (p.325) and Lemma 8 (p.326), and the
proof of Proposition 2 in §8 (p.328), where Lemma 8 is applied uniformly in the spectral
parameters and the result is integrated.
