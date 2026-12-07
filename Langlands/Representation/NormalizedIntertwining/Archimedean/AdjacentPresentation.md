# Presentations of adjacent intertwining operators for blocks of size one

`compactSpace_unitaryCompact_rclike` gives the compact topology on the standard unitary subgroup from `isCompact_unitaryCompact_set`.

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation`.

Let `F` be `ℝ` or `ℂ`, let `n` be a natural number and let `(i j)` be an adjacent
transposition, `j = i + 1`, of the blocks of the singleton shape `BlockShape.singletons n`
(`adjacentPerm i j` of the module `Archimedean.AdjacentLanding`). Let `π` be a family of blocks
of size one given by characters of `GL_1(F)`: over `ℝ` the characters `sgn^{ε_k} |·|^{e_k}` of
data `d k : RealCharacterData` (`realSingletonChar d`), over `ℂ` the characters
`(z/|z|)^{w_k} |z|^{2 e_k}` of data `d k : ComplexCharacterData` (`complexSingletonChar d`), in
both cases in the sense that the character lies in the space of `π_k` and every `K`-finite vector
`v` of `π_k` is `v(g) = χ_k(g) v(1)`. This module proves that for every additive Haar measure `μ`
on `F` the unnormalized intertwining operator `M((i j), π, ·)` has a presentation in the sense of
`IsUnnormalizedPresentation` (module `Archimedean.Basic`). The denominator is the reciprocal
Gamma factor that regularizes the rank-one chart integral, as a function of
`u(s) = s_i - s_j + e_i - e_j`:

- over `ℝ`: `RealRankOneMoments.chartRegularizer u = Γ(u/2)⁻¹ Γ((u+1)/2)⁻¹`;
- over `ℂ`: `ComplexRankOneMoments.chartRegularizer p u = Γ(u + p/2)⁻¹`, with
  `p = weightParity (d i) (d j)` (module `Archimedean.ComplexRankOneChart`), the parity of the
  sum of the two weights.

The entire continuation of the regularized chart integral is proved in the modules
`Archimedean.RealRankOneMoments`, `Archimedean.ComplexRankOneMoments` and
`Archimedean.SingletonAdjacentIntegral`; this module combines it with the landing theorem.

## Main results

- `exists_nhds_bound_of_isCompact`: a function `Φ(y, x)` continuous on `X × Y` is bounded on
  `U × K` for a compact `K` and some neighbourhood `U` of a given `x₀`.
- `isCompact_unitaryCompact_set`: the maximal compact subgroup `K = unitaryCompact F n` of
  `GL_n(F)` is compact (from `Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup`).
- `mem_permutationInversions_adjacentPerm`: `(i, j)` is an inversion of `(i j)`.
- `real_integral_comp_mul`, `complex_integral_comp_mul`: for every additive Haar measure `μ` on
  `F` and `c ∈ Fˣ`, `∫ φ(c z) dμ(z) = |c|_F⁻¹ ∫ φ dμ`, with `|·|_F` the normalized absolute
  value (`|c|` over `ℝ`, `|c|²` over `ℂ`). The complex case reduces to Lebesgue measure by
  uniqueness of Haar measure and writes `c z` as a rotation followed by the dilation by `|c|`.
- `real_adjacent_dominated`, `complex_adjacent_dominated`: if `Re(u(s)) > 0`, then for every
  `f ∈ I(π, s)_K` and every `g₀` there are a neighbourhood `U` of `g₀` and a constant `M` with
  `‖f(c(z) g)‖ ≤ M (1 + ‖z‖²)^{-ρ/2}` for all `z ∈ F` and `g ∈ U`, where `c(z)` is the signed
  chart and `ρ = Re(u(s)) + 1` over `ℝ`, `ρ = 2 Re(u(s)) + 2` over `ℂ`. The right side is
  integrable because `ρ > dim_ℝ F`; it is the integrable majorant chosen in the domination
  proofs. Proof: by `eval_adjacentSignedChart_real`
  (`z = cot θ`, `f(c(z) g) = (sin θ)^{u+1} f(k_θ g)` for a rotation `k_θ ∈ K`) and
  `eval_adjacentSignedChart_complex` (`f(c(z) g) = swapRadial(u, z) f(k_z g)`, `k_z ∈ K`) of the
  module `Archimedean.SingletonAdjacentEvaluation`, the integrand is a radial multiplier times a
  value `f(k g)` with `k ∈ K`. The multiplier is the complex number `(sin θ)^{u+1}` with
  `z = cot θ`, `θ ∈ (0, π)`, over `ℝ`, and `swapRadial(u, z)` over `ℂ`. In both cases its norm is
  the real radial weight `(1 + ‖z‖²)^{-ρ/2}`. The map `(g, k) ↦ f(k g)` is jointly continuous and
  `K` is compact, so `exists_nhds_bound_of_isCompact` gives a neighbourhood `U` of `g₀` and a
  constant `M` with `‖f(k g)‖ ≤ M` for all `k ∈ K` and all `g ∈ U`, uniformly in `k`. Only the
  compactness of `K` is used; `U` itself need not be compact (for the zero section it is the
  whole group). Taking norms gives the displayed bound.
- `real_chartRegularizer_ne_zero`, `complex_chartRegularizer_ne_zero`: the regularizers do not
  vanish for `Re(u) > 0` (the Gamma function has no zeros in the right half plane).
- **`exists_real_adjacentPresentation`**, **`exists_complex_adjacentPresentation`**: there is a
  `P : MeromorphicFamily π ((i j)π) id ((i j)·)` with `IsUnnormalizedPresentation μ (i j) π P`.
  These theorems state existence only; the convergence bound in `IsUnnormalizedPresentation` is
  itself existential. Their proofs construct `P` with denominator `P.den s` equal to the
  regularizer of `u(s)` and with the cone `Re(s_i - s_j) > Re(e_j - e_i)`, but neither the
  denominator nor the cone is part of their conclusions.
- **`exists_real_adjacentPresentation_of_angleIntegral`**: the real auxiliary theorem behind
  `exists_real_adjacentPresentation`. Given an entire function `r`, nonzero on `Re(u) > 0`, such
  that for every `f ∈ I(π, 0)_K` and `k ∈ K` the angle integral
  `∫_{(0, π)} (sin θ)^{u-1} f(k_θ k) dθ`, multiplied by `r(u)`, extends to an entire function of
  `u` from `Re(u) > 0`, it returns a presentation `P` together with the equality
  `P.den = fun s => r(u(s))`. This is the theorem that exposes the real denominator.

## Proof of the presentations

Let `C = {s | Re(u(s)) > 0}`, an open nonempty set.

For the real field, `exists_real_adjacentPresentation_of_angleIntegral` takes as inputs an
entire function `r`, nonzero on `Re(u) > 0`, and, for each `f ∈ I(π, 0)_K` and `k ∈ K`, an
entire function `H` such that for `Re(u) > 0` the angle kernel `θ ↦ (sin θ)^{u-1} f(k_θ k)` is
absolutely integrable on `(0, π)` and `H(u) = r(u) ∫_{(0, π)} (sin θ)^{u-1} f(k_θ k) dθ`. The
denominator of the resulting presentation is `den(s) = r(u(s))`. The proof of
`exists_real_adjacentPresentation` supplies these inputs with the fixed product
`r = RealRankOneMoments.chartRegularizer`, `r(u) = Γ(u/2)⁻¹ Γ((u+1)/2)⁻¹`, and obtains `H`
from the finite Fourier expansion of `θ ↦ f(k_θ k)`
(`RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors`, module
`Langlands.Representation.Archimedean.RealBlockFourierFinite`) and the continuation of
trigonometric-polynomial integrals (`RealRankOneFourier.exists_differentiable_trigPolyIntegral`,
module `Archimedean.RealRankOneFourier`). For the complex field `den(s)` is
`ComplexRankOneMoments.chartRegularizer` evaluated at `u(s)`.

1. For `s ∈ C`, `exists_adjacentIntertwining` (module `Archimedean.AdjacentLanding`) with the
   scaling identity and the domination above gives a `(𝔤, K)`-map
   `A(s) : I(π, s) → I((i j)π, (i j)s)` with `IsIntertwiningIntegral μ (i j) π s (A(s))`.
2. For `f ∈ I(π, 0)_K` let `f_s = borelFlatWeight.shift … 0 s f` be its flat section (the map
   `FlatWeight.shift` of the module `Archimedean.PrincipalSeriesKPicture`, applied to the flat
   weight `borelFlatWeight` of the module `Archimedean.BorelFlatWeight`); its restriction to `K`
   does not depend on `s` (`FlatWeight.kRestriction_shift`, also in
   `Archimedean.PrincipalSeriesKPicture`). For every `k ∈ K` the function
   `s ↦ den(s) · (A(s) f_s)(k)` on `C` extends to an entire function of `s`. Over `ℝ` this is
   `exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral` (module
   `Archimedean.SingletonAdjacentIntegral`), applied to the supplied `r` and `H`; it transports
   the continuation of the angle integral to the swap integral. The shorter theorem
   `exists_differentiable_real_adjacentSwapIntegral` of the same module concludes this only for
   the fixed product `RealRankOneMoments.chartRegularizer` and is not used here. Over `ℂ` it is
   `exists_differentiable_complex_adjacentSwapIntegral` (same module).
3. `exists_meromorphicFamily_of_continuation` (module `Archimedean.PrincipalSeriesContinuation`)
   turns these entire extensions into a meromorphic family `P` with `P.den = den` whose value at
   every `s ∈ C` is `A(s)`.
4. On the cone `Re(s_i - s_j) > Re(e_j - e_i)` of the inversion `(i, j)` one has `s ∈ C`, so
   `P.den s ≠ 0` and the value of `P` at `s` is the intertwining integral.
