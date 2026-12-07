# Landing of the adjacent intertwining integral for blocks of size one

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`), let `n` be a natural number and let `(i j)` be an
adjacent transposition, `j = i + 1`. For the shape `BlockShape.singletons n` the blocks are
characters `χ_k` of `GL_1(F)`, the parabolic is the upper triangular Borel subgroup and the
standard intertwining integral of `(i j)` is a one-dimensional integral over the coordinate
`z ∈ F` of the signed chart `c(z) = adjacentSignedChart F i j _ z = w⁻¹ n(z)`. Here
`w = weylRepresentative F (singletons n) (i j)` is the signed Tits lift of the transposition,
whose inverse is `w⁻¹ = D P` with `P = Matrix.swap F i j` the ordinary permutation matrix and
`D` the diagonal matrix with `-1` in position `i` and `1` elsewhere, and `n(z) = 1 + z E_{ij}`
is the transvection adding `z` times row `j` to row `i`. On the rows and columns `i, j` the
chart is the block `[[0, -1], [1, z]]`, and it is the identity elsewhere
(`adjacentSignedChart_apply`, module `Archimedean.SingletonAdjacentGeometry`). The sign matters:
by covariance, the factor `D` multiplies the integrand by `χ_i(-1)`, which is `-1` for an odd
real character, so the unsigned matrix `P n(z)` would give a different integral. This module proves that the integral
`g ↦ ∫_F f(c(z) g) dμ(z)` is a map of `(𝔤, K)`-modules `I(π, s) → I((i j)π, (i j)s)` and is the
standard intertwining integral, provided the integrand is dominated by an integrable function
locally uniformly in `g`. This is the classical rank-one computation of the intertwining
integral: the covariance of the integral under the Borel subgroup comes from the change of
variables `z ↦ (a_j / a_i) z` in the chart coordinate.

## Matrix identities for the signed chart

- `swapMatrix_mul_mul_swapMatrix_apply`: `(P M P)_{ab} = M_{σa, σb}` for the permutation matrix
  `P = Matrix.swap F i j` and `σ = (i j)`.
- `adjacentSwap_le_or`: for `j = i + 1` and `b ≤ a`, either `σb ≤ σa` or
  `(σa, σb) = (i, j)`, where `σ = (i j)`. The second case is the input `(a, b) = (j, i)`, whose
  image is `(σa, σb) = (i, j)`; it is the only input with `b ≤ a` for which the swapped
  inequality `σb ≤ σa` fails.
- `diagonalUnits_conj_mem_upperUnipotent`: conjugation by an invertible diagonal matrix
  preserves the upper unitriangular group.
- `permutation_swap_val`: the permutation matrix `permutation n F (i j)` is
  `Matrix.swap F i j`.
- `adjacentSignedChart_mul_unipotent`: for `u` upper unitriangular there is an upper
  unitriangular `v` with `c(z) u = v c(z + u_{ij})`.
- `transvection_mul_diagonalUnits`: `n(z) diag(a) = diag(a) n((a_j / a_i) z)`.
- `adjacentSignedChart_mul_diagonalUnits`: `c(z) diag(a) = diag(a ∘ (i j)) c((a_j / a_i) z)`.
- `adjacentSignedChart_mul_transvection`: `c(z) n(c) = c(z + c)`.
- `continuous_transvectionUnits`, `continuous_adjacentSignedChart`: `z ↦ n(z)` and `z ↦ c(z)`
  are continuous maps into `GL_n(F)`.

## Characters of the singleton Levi

- `blockHalfExponent_singletons_adjacent`: the half-sum exponents of the singleton shape satisfy
  `ρ_i - ρ_j = 1` for `j = i + 1`.
- `exists_singletonLevi_eq`: every Levi element of the singleton shape is `singletonLevi F t` for
  some `t : Fin n → Fˣ` (the determinants of its `1 × 1` blocks).
- `leviEmbedding_singletonLevi`: the Levi embedding of `singletonLevi F t` is the diagonal
  matrix `diag(t)`.
- `singletonCoordinateWeight χ s ρ k t = |t|_F^{s_k + ρ_k} χ_k(t)`, with `|·|_F` the normalized
  absolute value (`normalizedAbsUnits`).
- `characterInducingMultiplier_singletonLevi`: the inducing character
  `characterInducingMultiplier χ s` of the module `Archimedean.CharacterBlockInduction` at
  `diag(t)` is `∏_k |t_k|_F^{s_k + ρ_k} χ_k(t_k)`.
- `characterInducingMultiplier_adjacent_swap`: the inducing character of `(χ, s)` at
  `diag(t ∘ (i j))`, times `|t_j / t_i|_F⁻¹`, is the inducing character of
  `(χ ∘ (i j)⁻¹, s ∘ (i j)⁻¹)` at `diag(t)`. This is the identity behind the covariance of the
  intertwining integral: the Jacobian `|t_j / t_i|_F` of `z ↦ (t_j / t_i) z` shifts the
  exponents `s_i + ρ_i`, `s_j + ρ_j` to `s_j + ρ_i`, `s_i + ρ_j`.

## The chart integral

- `adjacentChartIntegral hne μ f g = ∫ f(c(z) g) dμ(z)`.
- `adjacentChartIntegral_unipotent`: for `F` with its Borel σ-algebra, `μ` translation
  invariant and `f` left invariant under the upper unitriangular group, the chart integral is left invariant under the upper
  unitriangular group (by `adjacentSignedChart_mul_unipotent` and translation of `z` by
  `u_{ij}`).
- `adjacentChartIntegral_diagonalUnits`: if `∫ φ(c z) dμ(z) = |c|_F⁻¹ ∫ φ dμ` for all `c ∈ Fˣ` and
  `f(diag(a) g) = w(a) f(g)`, then the chart integral at `diag(a) g` is
  `w(a ∘ (i j)) |a_j / a_i|_F⁻¹` times its value at `g`.

## Landing

`adjacentPerm i j` is the transposition `(i j)` typed as a permutation of the blocks of the
singleton shape, `Fin (singletons n).length`; this is the type of the permutations in
`permutedBlocks`, `permutedParameter` and `IsIntertwiningIntegral`.

**`exists_adjacentIntertwining`.** Equip `F` with its Borel σ-algebra (`[BorelSpace F]`). Let `π`
be a family of blocks of size one given by characters:
`χ_k` lies in the space of `π_k` and every `K`-finite vector `v` of `π_k` satisfies
`v(g) = χ_k(g) v(1)`. Let `μ` be an additive Haar measure on this Borel space `F` with
`∫ φ(c z) dμ(z) = |c|_F⁻¹ ∫ φ dμ`. Assume that for every `f ∈ I(π, s)_K` and every `g₀` there are
a neighbourhood `U` of `g₀` and an integrable `bound` with `‖f(c(z) g)‖ ≤ bound(z)` for all `z` and
all `g ∈ U`. Then there is a map `A : InducedMap π s ((i j)π) ((i j)s)` with
`IsIntertwiningIntegral μ (i j) π s A`: for every `f` and `g` the standard intertwining integrand
is integrable and its integral is `(A f)(g)`.

Proof. Let `L₀ f (g) = ∫ f(c(z) g) dμ(z)`. The integrand `z ↦ f(c(z) g)` is continuous, hence
almost everywhere strongly measurable for the Borel σ-algebra of `F`, and it is integrable by
the domination.

1. Smoothness and derivatives: by
   `Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives` (with
   the left-invariant derivatives `inducedLie π s (1 ⊗ X)` of `f`, which are again in
   `I(π, s)_K` and hence dominated), `L₀ f` is smooth and its derivative along `X` is
   `L₀` of the derivative of `f`.
2. `K`-finiteness: right translation by `k ∈ K` commutes with `L₀`, and `f` lies in a
   finite-dimensional `K`-stable subspace of `I(π, s)_K`, whose image under `L₀` is finite
   dimensional and contains the `K`-translates of `L₀ f`.
3. Covariance: by `adjacentChartIntegral_unipotent`, `adjacentChartIntegral_diagonalUnits`,
   the covariance `inducedKFinite_character_covariance` of `f` and
   `characterInducingMultiplier_adjacent_swap`, `L₀ f` has the character covariance of
   `I((i j)π, (i j)s)` with the characters `χ ∘ (i j)⁻¹`, and so lies in the induced space by
   `mem_inducedKFinite_of_character_covariance`.
4. The `(𝔤, K)`-map: `L₀` commutes with `K` (step 2) and with the Lie algebra (step 1), so it is
   an element of `InducedMap` by `mem_coefficientIntertwiners_of_real` (module
   `Archimedean.PrincipalSeriesContinuation`).
5. The standard integrand `adjacentSwapIntegrand F i j f g` over the inversion coordinates of
   `(i j)` is the chart integrand composed with the measure-preserving identification of the
   one inversion coordinate with `F` (`measurePreserving_adjacentSwapCoordinate`,
   `inv_weyl_mul_inversionRadical_adjacent`, module `Archimedean.SingletonAdjacentGeometry`),
   so it is integrable with integral `L₀ f (g)`.
