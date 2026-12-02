# Counting positive-depth quotients from depth groups and root values

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinear.QuotientCount`, namespace
`Langlands.Geometry.Building.GeneralLinearPositiveDepth`.

This module derives the five cardinality statements of `GeneralLinearPositiveDepthStatement`
in an abstract form. The data are:

- a group `G`, an injective homomorphism `φ : G →* GL_N(F)`, subgroups `H r` (`r : ℝ≥0`) with
  `φ(H r) = depthGroup y hr` for every `r > 0` ([`DepthLattice`](DepthLattice.md)), and
  `Hplus r = ⨆_{s > r} H s`;
- a set `Ψ` with a value map `val`, whose values are the numbers `y_k - y_l + m` (`k ≠ l`,
  `m ∈ ℤ`): every value has this form (`hval`), every such number is a value (`hex`), and
  `#{ψ ∈ Ψ | r ≤ val ψ < s} = Σ_{k ≠ l} (⌈s - (y_k - y_l)⌉ - ⌈r - (y_k - y_l)⌉)` for `r ≤ s`
  (`hcount`). Every qualifying triple `(k, l, m)` contributes to this count, even when several
  triples have the same value.

For `GL_N`, `H r = P_{x,r}`, `Ψ` is the set of affine roots and `val ψ = ψ(x)`
([`GeneralLinearProof`](../GeneralLinearProof.md)). `q` is the number of elements of `𝓀[F]`.

## Results

- `sum_depthExponent_sub`: the exponent `Σ_{k,l} (⌈s - c_{kl}⌉ - ⌈r - c_{kl}⌉)` of
  `|L_r / L_s|` is `N (⌈s⌉ - ⌈r⌉) + Σ_{k ≠ l} (⌈s - c_{kl}⌉ - ⌈r - c_{kl}⌉)` for `0 ≤ r ≤ s`
  (the diagonal entries have `c_{kk} = 0`).
- `card_quotient_eq_of_depthGroup`: `|H r / H s| = |L_r / L_s|` for `0 < r ≤ s`, since `φ` is
  injective (`Subgroup.relIndex_map_map_of_injective`), `card_depthGroup_quotient` and
  `card_depthLattice_quotient`.
- `exists_plus_eq`: **the strict-depth group.** For every `r` there is `s₀ > r` with
  `Hplus r = H s₀`, `⌈s₀⌉ = ⌊r⌋ + 1`, and no value `val ψ` in `(r, s₀)`. Take
  `δ = min(1, ⌊r⌋ + 1 - r, ⌊r - c_{kl}⌋ + 1 - (r - c_{kl}))` (positive) and `s₀ = r + δ/2`.
  For `r < t ≤ s₀`, `⌈t - c_{kl}⌉ = ⌊r - c_{kl}⌋ + 1` for all `k, l`, so `L_t = L_{s₀}` and
  `H t = H s₀`; for `t > s₀`, `H t ≤ H s₀` since `φ(H t) = M_t ⊆ M_{s₀}` and `φ` is injective.
  A value `y_k - y_l + m` in `(r, s₀)` would give an integer `m` in
  `(r - c_{kl}, ⌊r - c_{kl}⌋ + 1)`.
- `sum_sum_ite_eq_zero_one`: `Σ_k Σ_l [k ≠ l] = N (N - 1)`.
- `positiveDepth_card_assembly`: **the five statements.**
  1. `|H r / H s| = q^(N (⌈s⌉ - ⌈r⌉) + #{r ≤ val ψ < s})` for `0 < r ≤ s`, from
     `card_quotient_eq_of_depthGroup`, `sum_depthExponent_sub` and `hcount`.
  2. `|H n / Hplus n| = q^(N + #{val ψ = n})` for integers `n > 0`: by `exists_plus_eq` this is
     `|H n / H s₀|` with `⌈s₀⌉ = n + 1`, and `{n ≤ val ψ < s₀} = {val ψ = n}`.
  3. `|H r / Hplus r| = q^#{val ψ = r}` for non-integral `r > 0`: here `⌈r⌉ = ⌊r⌋ + 1 = ⌈s₀⌉`.
  4. If all `y_k - y_l` are integers, all values are integers. Then
     `{val ψ = n} = {n ≤ val ψ < n + 1/2}` has `Σ_{k ≠ l} 1 = N (N - 1)` elements by `hcount`,
     so item 2 gives `q^(N + N (N - 1)) = q^(N²)`; and `{val ψ = r}` is empty for non-integral
     `r`, so item 3 gives `1`.
  5. If no value is `0`, no value is an integer `n`: from `val ψ = y_k - y_l + m = n`, `hex`
     gives a value `y_k - y_l + (m - n) = 0`. So item 2 gives `q^N`.
