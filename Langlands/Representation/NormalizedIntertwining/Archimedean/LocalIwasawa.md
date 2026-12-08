# Smooth local Iwasawa factorization in `GL_N(ℝ)` and `GL_N(ℂ)`

Let `F` be `ℝ` or `ℂ` (any `RCLike` field). The main theorem,
`Langlands.NormalizedIntertwining.Archimedean.exists_local_iwasawa`, states that for every
invertible `N × N` matrix `g₀` over `F` there are maps `p` and `κ` from matrices to matrices,
both `C^∞` (over `ℝ`) at `g₀`, such that every matrix `y` in a neighbourhood of `g₀`
factors as `y = p(y) κ(y)` with `p(y)` upper triangular and `κ(y)` in the unitary group.

This is a local, smooth form of the Iwasawa decomposition `GL_N(F) = B · U(N)` (upper
triangular times unitary). The Library's `Langlands.LinearAlgebra.TriangularUnitary` gives the
factorization of a single invertible matrix, with no smoothness; this file adds smooth
dependence near a point. It is proved here directly from the inverse function theorem.

## The chart at the identity

The real vector space of matrices splits as `𝔟 ⊕ 𝔨`, where `𝔟` is the upper triangular
matrices with real diagonal and `𝔨` is the skew-Hermitian matrices. The projection to `𝔨` is
`LocalIwasawa.skewPart`: it keeps the strictly lower entries `X i j` (`j < i`), puts
`-star (X j i)` above the diagonal and `i · Im (X i i)` on the diagonal.
`LocalIwasawa.upperPart X = X - skewPart X` is upper triangular
(`upperPart_isUpperTriangular`), and `skewPart X` is skew-Hermitian (`star_skewPart`), so its
exponential is unitary (`exp_skewPart_mem`). Both projections are real linear and continuous
(`skewPartCLM`, `upperPartCLM`).

The chart is `LocalIwasawa.chartMap X = (1 + upperPart X) · exp (skewPart X)`. It is `C^∞`
(`contDiff_chartMap`), sends `0` to `1` (`chartMap_zero`), and its derivative at `0` is
`upperPart + skewPart = id` (`hasFDerivAt_chartMap`), from the product rule and the derivative
of the exponential at `0`.

## Proof of the main theorem

By the inverse function theorem (Mathlib's `ContDiffAt.toOpenPartialHomeomorph` and
`ContDiffAt.to_localInverse`), `chartMap` has a local inverse `ψ` that is `C^∞` at `1`, with
`chartMap (ψ z) = z` for `z` in an open set containing `1`.

Write `g₀ = b₀ u₀` with `b₀` invertible upper triangular and `u₀` unitary
(`TriangularUnitary.exists_upperTriangular_mul_unitary`), and set
`h y = b₀⁻¹ y u₀*`, a smooth map with `h g₀ = 1`. The theorem takes

- `p y = b₀ (1 + upperPart (ψ (h y)))`, a product of upper triangular matrices;
- `κ y = exp (skewPart (ψ (h y))) u₀`, a product of unitary matrices.

Both are `C^∞` at `g₀` as composites of `ψ`, `h`, the linear projections and the exponential
(which is analytic). For `y` near `g₀`, `h y` lies in the target of the local inverse, so
`y = b₀ (h y) u₀ = b₀ chartMap (ψ (h y)) u₀ = p y · κ y`.

## At the identity, with derivatives

`exists_local_iwasawa_one` is the factorization near `g₀ = 1` taken directly from the chart:
`p(y) = 1 + upperPart(φ⁻¹(y))` and `κ(y) = exp(skewPart(φ⁻¹(y)))`, with `φ⁻¹` the local inverse
of `chartMap` at `0`. Then `p(1) = κ(1) = 1`, both are smooth at `1`, and since `φ⁻¹(1) = 0`
and the derivative of `φ⁻¹` at `1` is the identity (inverse of `hasFDerivAt_chartMap`), the
derivatives at `1` are `p'(1) = upperPart` and `κ'(1) = skewPart` (using that the derivative
of the matrix exponential at `0` is the identity). Near `1`, `y = p(y) κ(y)` with `p(y)` upper
triangular and `κ(y)` unitary.
