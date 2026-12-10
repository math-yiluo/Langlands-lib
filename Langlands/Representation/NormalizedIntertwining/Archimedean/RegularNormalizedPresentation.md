# Normalized archimedean presentations that are regular far to the right

A presentation `P` of the normalized operators `N(σ, π, ·)` (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1, p. 607) is only determined up to a scalar entire function: `IsNormalizedPresentationWith` asks for a cleared identity `P.num / P.den = r(σ, π, ·)⁻¹ · P₀.num / P₀.den`, and both sides of that identity may be multiplied by a common entire function vanishing on a whole region. This module produces, from any normalized presentation with witnesses `ds`, `P₀`, a normalized presentation with the same witnesses whose denominator is nonzero on a whole region `Re(s_i − s_j) > c`. In that region the open-cell identity of the module `OpenCellNormalized` then determines the normalized operator.

## Definitions

- `IsRegularOnInversionRegion P c`: for a presentation `P` of operators for the permutation `σ`, the denominator `P.den s` is nonzero at every `s` with `Re(s_i − s_j) > c` for all inversions `(i, j)` of `σ`.

## Results

- `normalizingNumerator_ne_zero_of_lt`: if the pair `L`-factors of the parameter system `S` are regular in the right half-plane cut out by the exponents (the hypothesis `hL` of `exists_isNormalizedPresentationWith`), then `normalizingNumerator S σ ds s ≠ 0` whenever `Re(s_i − s_j) > 2E` for every inversion `(i, j)`, where `E = parameterExponentBound ds`.
- `exists_mem_inversionRegion`: every region `Re(s_i − s_j) > c` over the inversions of `σ` contains a point, namely `s_i = −(|c| + 1) i`.
- `exists_regular_normalizedPresentationWith`: let the `ε`-factors of `S` be entire and its pair `L`-factors regular as above. If `IsNormalizedPresentationWith S a σ π ds P₀ P'`, then there are `P` and `c` with `IsNormalizedPresentationWith S a σ π ds P₀ P` and `IsRegularOnInversionRegion P c`.
- `exists_openCellIntertwining_eq_num_regular`: for the interchange of the two blocks of `blockShape r t`, under the same hypotheses on `S` and for a normalized presentation with witnesses `ds`, `P₀`, and every Haar measure `μ` on `K`, there are a normalized presentation `P` with the same witnesses, a real `c₀` and `κ > 0` with the following properties. First, `μ = κ ·` the self-dual measure of `ψ_a`. Second, whenever `c₀ < Re(s 0 − s 1)`, `P` is regular at `s`, and every intertwining integral `A` for `μ` at `s` satisfies, on every `f`,

  `(normalizingDenominator(s) · P.den s) • openCellIntertwining A f = (κ^{#inversion coordinates} · normalizingNumerator(s)) • openCellNumerator P s f`.

## Proof

`normalizingNumerator_ne_zero_of_lt` checks the hypothesis of `hL` for each factor `L(1 + s_i − s_j, π_i × π̃_j)` of the numerator: for `x` in `ds i` and `y` the dual of an element of `ds j`, the absolute values of the real exponents of `x` and `y` are at most `E` (`le_parameterExponentBound`), so the real part `1 + Re(s_i − s_j) + Re x + Re y` exceeds `1 + 2E − E − E = 1 > 0`.

For `exists_regular_normalizedPresentationWith`, the unnormalized presentation `P₀` is regular when `Re(s_i − s_j) > c₀` for all inversions (`IsUnnormalizedPresentation`). Put `c = max(c₀, 2E)`. On the region beyond `c` both `normalizingNumerator` and `P₀.den` are nonzero, and the region contains a point by `exists_mem_inversionRegion`. So `normalizePresentation P₀` is defined. Its denominator is the product `normalizingNumerator · P₀.den`, which is nonzero on the region. Its numerators are `normalizingDenominator • P₀.num`, so the cleared identity holds by `smul_smul`, as in `normalizePresentation_isNormalized`.

`exists_openCellIntertwining_eq_num_regular` applies `exists_regular_normalizedPresentationWith` and then `exists_openCellIntertwining_eq_num` to the new presentation, with `c₀` the larger of the two thresholds. The only inversion of the interchange of two blocks is `(0, 1)` (`permutationInversions_swap_adjacent`), so the region condition is `Re(s 0 − s 1) > c₀`.
