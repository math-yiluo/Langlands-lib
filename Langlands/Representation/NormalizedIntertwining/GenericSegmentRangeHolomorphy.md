# Holomorphy of the steps between the images of `A₂` and `A₃` (MW §I.11)

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeHolomorphy`
proves holomorphy of the normalized operators. These operators connect two orders of the
flattened list of square-integrable factors of `π'`: the move by `w'` and the move by `w w'`.
The comparison of the images in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(Ann. Sci. ÉNS 22, 1989), §I.11, p. 642, uses them. The criterion is
`normalizedHolomorphic_of_neg_one_lt` (module `SquareIntegrableHolomorphy`): for
square-integrable blocks, holomorphy when `-1 < Re(s_a - s_b)` on every inversion `(a, b)`. It
extends MW §I.1 (2), which assumes tempered blocks and `Re(s_a - s_b) ≥ 0` on the inversions. It assumes `NormalizedCocycleStatement` and
`TemperedHolomorphyStatement`. The orders and their inversions come from the module
`GenericSegmentRangeKeys`.

## General criteria

- `normalizedHolomorphic_of_arrangements`: let `Z` be irreducible, admissible, unitarizable
  and square-integrable blocks with parameter `z`, and let `f, g, ρ` be permutations with
  `ρ f = g`. Suppose that `-1 < Re(z_x - z_{x'})` whenever `f x < f x'` and `g x' < g x`.
  Then `N(ρ, fZ, fz)` is holomorphic. The inversion `(a, b)` of `ρ` on `fZ` is the pair
  `x = f⁻¹ a`, `x' = f⁻¹ b`.
- For `refinedParameter_normalizedHolomorphic`, suppose `-ε < Re(s_i - s_j)` for `i < j`, and
  `|v| < 1/2`, `ε ≤ 1 - 2|v|`. Then every `N(ρ, Z, t)` on square-integrable blocks is
  holomorphic at the refined parameter `t = refinedParameter B S v s`. The estimate
  `refinedParameter_neg_one_lt` gives `-1 < Re(t_a - t_b)` for `a < b`.

## The parameters of the refined segment list

Let the refined block of `π'` with key `(i, l, c)` carry the exponent `v_{i,l}`. Then
`flatSegment_refinedParameter` gives its entry of the refined parameter of
`λ'(t) = w'⁻¹ λ(t)` as `k_i / 2 - c + t_i + v_{i,l}`. The value of `segmentParameter` gives
this. `flatSegment_refinedParameter_neg_one_lt` applies when `|v| < 1/2` and the keys
`(i, l, c)`, `(i, l', c')` share the segment with `c < c'`. The difference then has real part
`(c' - c) + v_{i,l} - v_{i,l'} > 0 > -1`.

## The four steps

Let `r` be the move by `w'`, `r₃` the move by `w w'`, `y₁ = flatSegmentArrangement` and
`β = flatSegmentReversal`. Define `α = flatSegmentRegrouping = y₁ r⁻¹` and
`γ = flatSegmentUngrouping = r₃ (β y₁)⁻¹`, so that `γ β α r = r₃`. In MW's notation of printed
p. 642, `α`, `β` and `γ` are `v`, `μ` and `τ`, and `γ β α = τ μ v` is the lift of `w`. Let `Z` be
square-integrable blocks on the flattened list, `|v| < 1/2` and `z` the refined parameter
above. Each statement below applies `normalizedHolomorphic_of_arrangements`. The inversion
condition comes from the corresponding inversion lemma of `GenericSegmentRangeKeys`, then
`flatSegment_refinedParameter_neg_one_lt`.

- `flatSegmentRegrouping_holomorphic`: `N(α, rZ, rz)` is holomorphic.
- `flatSegmentUngrouping_reversal_holomorphic`: `N(γβ, y₁Z, y₁z)` is holomorphic.
- `flatSegmentReversal_holomorphic`: `N(β, y₁Z, y₁z)` is holomorphic.
- `flatSegmentUngrouping_holomorphic`: `N(γ, β(y₁Z), β(y₁z))` is holomorphic. The statement
  uses the nested permuted blocks and parameters.

## The move from `w'` to `w w'`

- `flatSegmentMove_reversal_holomorphic` proves that `N(r₃ r⁻¹, rZ, rz)` is holomorphic.
  By `flatSegment_inversion_move_reverseMove`, the keys in an inversion have the same
  original segment index `i` and copy indices `c < c'`. The inner indices `l` and `l'`
  can differ. The real difference `c' - c + v_{i,l} - v_{i,l'}` is positive because
  the shifts have absolute value less than `1/2`.
