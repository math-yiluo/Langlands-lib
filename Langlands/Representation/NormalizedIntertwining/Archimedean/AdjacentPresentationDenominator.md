# Adjacent presentations with their chart denominators

Let `F` be `ℝ` or `ℂ`, `n` a natural number and `(i j)` an adjacent transposition, `j = i + 1`, of the blocks of the singleton shape `BlockShape.singletons n` (`adjacentPerm i j`). Let `π` be a family of blocks of size one given by characters of `GL_1(F)`:

- over `ℝ`, the characters `sgn^{ε_k} |·|^{e_k}` of data `d k : RealCharacterData` (`realSingletonChar d`);
- over `ℂ`, the characters `(z/|z|)^{w_k} |z|^{2 e_k}` of data `d k : ComplexCharacterData` (`complexSingletonChar d`).

In both cases the character lies in the space of `π_k`, and every `K`-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)`. The module `AdjacentPresentation` proves that, for every additive Haar measure `μ` on `F`, the unnormalized intertwining operator `M((i j), π, ·)` has a presentation in the sense of `IsUnnormalizedPresentation`. This module states the same result with the denominator of the presentation made explicit, as a function of `u(s) = s_i - s_j + e_i - e_j`. The explicit denominator is what later products over inversions need.

## Statements

- `exists_real_adjacentPresentation_with_denominator`: over `ℝ` there is a `P : MeromorphicFamily π ((i j)π) id ((i j)·)` with `IsUnnormalizedPresentation μ (i j) π P` and `P.den s = RealRankOneMoments.chartRegularizer (u(s)) = Γ(u(s)/2)⁻¹ Γ((u(s)+1)/2)⁻¹` for every `s`.
- `exists_complex_adjacentPresentation_with_denominator`: over `ℂ` the same holds with `P.den s = ComplexRankOneMoments.chartRegularizer p (u(s)) = Γ(u(s) + p/2)⁻¹`, where `p = weightParity (d i) (d j)` is the parity of the sum of the two weights.

## Proofs

The proofs follow the proofs of `exists_real_adjacentPresentation` and `exists_complex_adjacentPresentation` of the module `AdjacentPresentation`, and record the denominator. Let `C = {s | Re(u(s)) > 0}`, an open nonempty set.

1. For `s ∈ C`, `exists_adjacentIntertwining` (module `AdjacentLanding`) gives a `(𝔤, K)`-map `A(s) : I(π, s) → I((i j)π, (i j)s)` with `IsIntertwiningIntegral μ (i j) π s (A(s))`. Its inputs are the scaling identities `real_integral_comp_mul`, `complex_integral_comp_mul` and the dominations `real_adjacent_dominated`, `complex_adjacent_dominated`.
2. For `f ∈ I(π, 0)_K`, let `f_s` be its flat section for the flat weight `borelFlatWeight`. Its restriction to `K` does not depend on `s`. For every `k ∈ K`, `exists_differentiable_real_adjacentSwapIntegral` and `exists_differentiable_complex_adjacentSwapIntegral` (module `SingletonAdjacentIntegral`) extend `s ↦ den(s) · (A(s) f_s)(k)` from `C` to an entire function of `s`. Here `den` is the regularizer of `u(s)`.
3. `exists_meromorphicFamily_of_continuation` (module `PrincipalSeriesContinuation`) turns these extensions into a meromorphic family `P` with `P.den = den`, whose value at every `s ∈ C` is `A(s)`. The regularizers do not vanish on `C` (`real_chartRegularizer_ne_zero`, `complex_chartRegularizer_ne_zero`).
4. On the cone `Re(s_i - s_j) > Re(e_j - e_i)` of the inversion `(i, j)` one has `s ∈ C`, so `P.den s ≠ 0` and the value of `P` at `s` is the intertwining integral. The identity `P.den = den` is the extra conclusion.
