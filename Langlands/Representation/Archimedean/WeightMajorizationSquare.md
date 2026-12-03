# Majorization and a sum-of-squares bound for integer weights

This module contains the combinatorics of weights used in the proof of
`SpecialUnitaryRegularHarmonicStatement`, the concentration of harmonic forms with regular
coefficients for `SU(p, n - p)` in degree `p (n - p)`. The results are about integer
vectors `Fin n → ℤ` and finite sets of indices. All declarations are in namespace
`Langlands.Archimedean`.

## Role in the proof

In the language of Knapp–Vogan, *Cohomological Induction and Unitary Representations* (1995),
Lemma 4.140 (printed p. 308) bounds `|w(λ + δ) - δ + ∑_{α ∈ S} α|²` from below by `|λ|²`, with
equality only for `S = Δ⁺(w)`, and the proof of the first part of Theorem 4.139 (printed p. 309)
combines this with `|η|² ≤ |λ|²` for the weights `η` of the representation. For `𝔤𝔩_n` with
integer weights, this module proves the corresponding statement in the form needed:
`sum_sq_le_and_eq_of_isMajorizedBy` applied to a weight `ν` of the representation (majorized by
the highest weight `l`) and to the vector `ρ^A - ⟨y⟩` attached to a tuple `y` of roots of the
nilradical (majorized by `ρ`, by `isMajorizedBy_blockRank_sub_tupleWeight`). The proof here is
elementary: Abel summation and counting in tournaments.

## Abel summation

- `sum_range_mul_eq_abel`: `∑_{i<k} d_i w_i = ∑_{j<k} D_{j+1} (w_j - w_{j+1}) + D_k w_k` with
  `D_k = ∑_{i<k} d_i`.
- `sum_range_partial_le_sum_mul`, `sum_mul_nonneg_of_partial`: if the partial sums `D_k`,
  `k ≤ n`, are nonnegative, `D_n = 0`, and `w` is nonincreasing on `[0, n)`, then
  `∑_{i<n} d_i w_i ≥ 0`.
- `eq_zero_of_sum_mul_eq_zero`: if moreover `w` is strictly decreasing on `[0, n)` and the sum is
  `0`, then `d_k = 0` for all `k < n`.

## Majorization

- `IsMajorizedBy l ν`: for every `S ⊆ Fin n`, `∑_{i ∈ S} ν_i ≤ ∑_{j < |S|} l_j`, and
  `∑ ν = ∑ l`. When `l` is nonincreasing this is the usual majorization of `ν` by `l`.
- `finExtend f`: extension by `0` of `f : Fin n → ℤ` to `ℕ`; `finExtend_val`,
  `sum_range_finExtend`.
- `isMajorizedBy_partial`: for a permutation `π`, the partial sums of `l - ν ∘ π` are
  nonnegative and the total is `0`.
- `sum_mul_le_of_isMajorizedBy`: if `w ∘ π` is antitone, `∑ ν_i w_i ≤ ∑ l_j w_{π j}`.
- `eq_of_sum_mul_eq_of_isMajorizedBy`: if `w ∘ π` is strictly antitone and equality holds, then
  `ν ∘ π = l`.
- `sum_sq_le_and_eq_of_isMajorizedBy` (**sum-of-squares bound**): if `l + ρ` is strictly
  decreasing, `ν` is majorized by `l` and `κ` by `ρ`, then `∑ (ν_i + κ_i)² ≤ ∑ (l_i + ρ_i)²`;
  and if equality holds there is a permutation `π` with `ν = l ∘ π` and `κ = ρ ∘ π`.

  Proof: let `w = ν + κ` and choose `π` with `w ∘ π` antitone (sorting with `Tuple.sort`).
  By `sum_mul_le_of_isMajorizedBy` for `ν` and for `κ`,
  `∑ w² = ∑ ν w + ∑ κ w ≤ ∑ (l + ρ)(w ∘ π) =: P`. Expanding squares,
  `2 P + Q = ∑ (l + ρ)² + ∑ (w ∘ π)²` with `Q = ∑ (l + ρ - w ∘ π)² ≥ 0`, and
  `∑ (w ∘ π)² = ∑ w²`; hence `∑ w² + Q ≤ ∑ (l + ρ)²`. In the equality case `Q = 0`, so
  `w ∘ π = l + ρ` is strictly decreasing, and `eq_of_sum_mul_eq_of_isMajorizedBy` (whose
  hypothesis now holds for `ν` and for `κ`) gives `ν ∘ π = l` and `κ ∘ π = ρ`.

## Block orders

For `A : Finset (Fin n)`:

- `BlockPrec A i j` (`i ≺ j`): `i ∈ A` and `j ∉ A`, or `i`, `j` in the same block and `i < j`.
  It is a strict total order (`blockPrec_irrefl`, `blockPrec_asymm`, `blockPrec_trans`,
  `blockPrec_total`); for `A = univ` it is `<` (`blockPrec_univ`).
- `blockRank A i = #{j | i ≺ j}`, written `ρ^A`; `ρ = blockRank univ` is
  `i ↦ n - 1 - i` (`blockRank_univ`). The ranks are injective with image `{0, …, n - 1}`
  (`blockRank_injective`, `image_blockRank`, `sum_comp_blockRank`), and
  `blockRank A i + #{j | j ≺ i} = n - 1` (`blockRank_add_card_prec`).
- `two_mul_card_pairs` counts `(|S|² - |S|) / 2` pairs `i, j ∈ S` with `i ≺ j`.
  `card_cross_add` counts pairs between `S` and `Sᶜ` using the two orientations.
  `sum_card_filter_eq_card_product` counts all pairs between two sets. By `sum_blockRank`,
  the ranks over `S` count the ordered pairs inside `S` plus those leaving `S`.

## Tuples of index pairs

- `tupleWeight y = ∑_m (e_{(y m).1} - e_{(y m).2})` for `y : Fin r → Fin n × Fin n`, written
  `⟨y⟩`. For injective `y`, this is the weight of the wedge of the matrix units `E_{y m}`.
  The sums of entries are given by `sum_tupleWeight` and `sum_univ_tupleWeight`, with total `0`.
- `isMajorizedBy_blockRank_sub_tupleWeight` (**tournament majorization**): if `y` is injective
  and every `y m = (a, b)` has `a ∈ A`, `b ∉ A`, then `ρ^A - ⟨y⟩` is majorized by `ρ`. The
  vector `ρ^A - ⟨y⟩` is the score vector of the tournament of the order `≺` with the edges
  `a → b` of `y` reversed (injectivity of `y` makes each edge reversed at most once). The
  score sum of a set `S` of vertices is at most the number of pairs inside `S` plus the number
  `|S| |Sᶜ|` of pairs between `S` and `Sᶜ` (`card_cross_add`), which is `∑_{j < |S|} ρ_j`; and
  the total is `∑ ρ`.
- `sum_sq_add_blockRank`: `∑ (μ_i + ρ^A_i)² = ∑ μ_i² + ∑_{i ≺ j} (μ_i - μ_j) + (n - 1) ∑ μ_i +
  ∑_{k < n} k²`. The first two terms on the right sum to `blockValue A μ` in
  `SpecialLinearRegularWeights`.
- `sum_blockRank_add_sum_blockRank_compl` (**the `p q` identity**):
  `∑_{a ∈ A} ρ^A_a + ∑_{b ∉ A} ρ^{Aᶜ}_b = ∑_{k < n} k + |A| |Aᶜ|`, since the first block of
  `≺_A` is `A` and that of `≺_{Aᶜ}` is `Aᶜ`.
