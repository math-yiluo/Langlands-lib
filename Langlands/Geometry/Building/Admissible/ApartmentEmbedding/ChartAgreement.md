# Agreement of charts of `B(M)_S`

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartAgreement`, shows
that the translation action of `V(S)` on `B(M)_S` does not depend on the chart used to compute
it. It then derives how `N_G(S)(F)` acts on a chart. Declarations are in the namespace
`Langlands.Geometry.Building.ApartmentEmbedding`.

## Contents

Here `m` is a metric on `B_M.ReducedBuilding` with `IsChartMetric B_M m`
(module `ChartMetric`). `y + v` denotes the chart translate
`B_M.chartTranslate h φ y v = h · (φ_* v + y)`.

| Lean name | Content |
| --- | --- |
| `IsChartMetric.dist_chartTranslate` | `dist (y + a) (y + b) = ‖[φ_* (a - b)]‖`, the norm in `V(S')/V(S')^Φ` of the class of `φ_* (a - b)`; as a function of `a - b` this is only a seminorm |
| `norm_mk_cocharacterMapReal_smul` | `‖[φ_* (r • x)]‖ = |r| ‖[φ_* x]‖` |
| `IsChartMetric.chartTranslate_eq` | Two charts `(h₁, φ₁, y₁)`, `(h₂, φ₂, y₂)` with `IsChartTorusMap … 1 hᵢ φᵢ` that agree at `0` agree everywhere: `chartTranslate h₁ φ₁ y₁ = chartTranslate h₂ φ₂ y₂` |
| `IsChartMetric.normalizer_smul_chartTranslate_eq` | If `e_M(n) · (h · y₀) = y₀ + u` for `n ∈ N_G(S)(F)`, then `e_M(n) · (y₀ + v) = y₀ + (u + n · v)` for all `v ∈ V(S)` |

## Proofs as implemented

`IsChartMetric.chartTranslate_eq`. Let `E ⊆ V(S)` be the set where the two charts agree. It
contains `0`.

1. *Lattice translations.* `e_M(c(ϖ))` acts on both charts by `v ↦ v + (-1) ⊗ c`
   (`IsChartTorusMap.latticeSection_smul_chartTranslate`). Applied to `-c`, this shows that `E`
   is stable under `v ↦ v + 1 ⊗ c`, and hence under `v ↦ v + k ⊗ c` for `k ∈ ℤ`.
2. *Convexity.* Let `v, w ∈ E` and `0 ≤ t ≤ 1`, and put `x = w - v`. For `i = 1, 2` let
   `pᵢ(x) = ‖[φᵢ_* x]‖`, a seminorm on `V(S)`. Chart `i` preserves the pseudodistance
   `pᵢ(a - b)`: the images of `a` and `b` are at distance `pᵢ(a - b)` (`dist_chartTranslate`).
   The seminorm `pᵢ` may have a nonzero kernel, in which case the chart is not injective. The
   argument below uses only this distance formula. Since the charts agree at `v` and `w`,
   `p₁(x) = p₂(x) =: p`, both being the distance between the common images of `v` and `w`. By
   `norm_mk_cocharacterMapReal_smul`, the two images of `v + t x` are both at distance `t p`
   from the common image of `v` and at distance `(1 - t) p` from the common image of `w`. These
   two distances add up to the distance `p` between those common points. In an NPC space such
   a point is unique (`Metric.KP.eq_of_dist_eq_of_dist_add_eq`, from
   `Langlands.Geometry.Metric.KPGeodesicUniquenessProof`). So `v + t x ∈ E`.
3. *Real multiples.* For `r ∈ ℝ`, `v + ⌊r⌋ ⊗ c` and `v + (⌊r⌋ + 1) ⊗ c` lie in `E`, and
   `v + r ⊗ c` is a convex combination of them. Induction on tensors then gives `v + x ∈ E` for
   all `x ∈ V(S)`, so `E = V(S)`.

`IsChartMetric.normalizer_smul_chartTranslate_eq`. By `IsChartTorusMap.normalizer` the chart
`(e_M(n) h, σ_n⁻¹ ≫ φ, y₀)` is again a chart through which `S` acts. By
`normalizer_smul_chartTranslate` it is the image of the chart `(h, φ, y₀)` under `e_M(n)`,
reparametrized by `v ↦ n · v`. At `0` it agrees with the chart `(h, φ, φ_* u + y₀)` by the
hypothesis on `u`, so `chartTranslate_eq` identifies the two charts. Rewriting with
`chartTranslate_add` gives the formula.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:

- §14.4 (printed p.498) recalls Proposition 9.7.2(1): there is an action of `V(S/A_G)` on
  `B(M)_S` whose restriction to each apartment `A(T, M)` with `S ⊆ T` is the translation action.
  `chartTranslate_eq` is the part of this used here, namely that the translates computed in two
  charts through `S` agree once the base points agree.
- In the proof of Proposition 14.4.1 (printed p.499), `N_G(S)(k)` acts on the preimage `Y` "by
  affine transformations, and its derivative is the Weyl action". This is
  `normalizer_smul_chartTranslate_eq`.
