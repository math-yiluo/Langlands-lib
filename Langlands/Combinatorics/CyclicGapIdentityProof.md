# Proof: an alternating sum over the subsets of a cycle

This module proves `Langlands.Combinatorics.cyclicGapIdentity : CyclicGapIdentityStatement`, the
statement of `Langlands.Combinatorics.CyclicGapIdentityStatement`: for `m > 0` and a real
`Q > 1`,

  `∑_{∅ ≠ t ⊆ {0, …, m-1}} (-1)^{|t|-1} ∏_{s ∈ t} [gap_t(s)]⁻¹ = (-1)^{m-1} / (Q^m - 1)`,

where `[g] = ∏_{k=1}^{g} (Q^k - 1)` and `gap_t(s)` is the cyclic gap of `t` at `s` modulo `m`.
The proof translates every subset so that it contains `0`, splits off the first gap to obtain a
convolution recursion, and solves that recursion with formal power series. The auxiliary
declarations live in the namespace `Langlands.Combinatorics.CyclicGapIdentity`.

## Weights

`gapWeight Q g = [g]⁻¹` (written `w(g)` below). `gapWeight_zero` gives `w(0) = 1`, and
`pow_mul_gapWeight_succ` gives `Q^{n+1} w(n+1) = w(n+1) + w(n)`, which follows from
`[n+1] = [n] (Q^{n+1} - 1)` (`unnormalizedQFactorial_succ`) and the positivity of the factors
for `Q > 1` (`pow_sub_one_pos`, `unnormalizedQFactorial_pos`).

## Solving the convolution recursion

`eq_of_convolution` proves, for `Q > 1`: if `Y : ℕ → ℝ` has `Y 0 = 0` and

  `∑_{g=0}^{n} w(g) Y(n - g) = n w(n)` for all `n`,

then `Y(n+1) = (-1)^n / (Q^{n+1} - 1)` for all `n`. In the ring of formal power series over `ℝ`,
put `F = ∑ w(n) Xⁿ`, `E = ∑ Y(n) Xⁿ` and `DF = ∑ n w(n) Xⁿ`. The hypothesis says `F E = DF`.
Write `rescale Q` for the substitution `X ↦ Q X`. The identity for `w` gives
`rescale Q F = (1 + X) F` and `rescale Q DF = X F + (1 + X) DF`. Applying `rescale Q` to
`F E = DF` and substituting these relations yields
`F · (1 + X) · rescale Q E = F · (X + (1 + X) E)`. Since `F` has constant coefficient `1`, it
can be cancelled. Comparing the coefficients of `X^{n+1}` gives

  `Q^{n+1} Y(n+1) + Qⁿ Y(n) = [n = 0] + Y(n+1) + Y(n)`,

that is, `(Q^{n+1} - 1) Y(n+1) = [n = 0] - (Qⁿ - 1) Y(n)`. Induction on `n` from `Y 0 = 0` gives
the closed form.

## Cyclic gaps

For `t ⊆ {0, …, m-1}`:

- `cyclicGap_eq_of_next`: if `u` is the next element of `t` after `s`, then `gap_t(s) = u - s`;
- `cyclicGap_eq_of_max`: at the largest element `s` of `t`, whose least element is `a`,
  `gap_t(s) = m - s + a`;
- `cyclicGap_image_add`: translating `t` by `a` without wrapping past `m` does not change its
  gaps;
- `cyclicGap_insert_zero_zero` and `cyclicGap_insert_zero_add`: for `1 ≤ g ≤ m` and a set
  `t ∋ 0` contained in `{0, …, m - g - 1}`, the set `T = {0} ∪ (g + t)` has gap `g` at `0`, and
  its gap at `g + s` is the gap of `t` at `s` modulo `m - g`.

## The rooted sum

`cyclicTerm Q m t = (-1)^{|t|-1} ∏_{s ∈ t} w(gap_t(s))` is the summand of the statement, and

  `rootedSum Q m = ∑_{0 ∈ t ⊆ {0, …, m-1}} (m - max t) · cyclicTerm Q m t`.

`sum_nonempty_eq_rootedSum` shows that the sum of the statement equals `rootedSum Q m`. A
nonempty set `t` corresponds bijectively to the pair `(t - min t, min t)`, where `t - min t`
contains `0` and `min t < m - max (t - min t)`. Translation does not change the term
(`cyclicTerm_image_add`), and for each set `t₀ ∋ 0` there are exactly `m - max t₀` admissible
translations, which gives the weight.

`rootedSum_rec` proves, for `m ≥ 1`,

  `rootedSum Q m + ∑_{g=1}^{m-1} w(g) · rootedSum Q (m - g) = m · w(m)`.

The set `{0}` contributes `m · w(m)` to `rootedSum Q m`. Every other set `T ∋ 0` has a first
gap `g = gap_T(0)` with `1 ≤ g ≤ m - 1`, and `T = {0} ∪ (g + t)` for a unique set `t ∋ 0` in
`{0, …, m - g - 1}`. By the gap lemmas, the term of `T` is `-w(g)` times the term of `t` modulo
`m - g`, and the two weights agree: `m - max T = (m - g) - max t` (`sup_insert_zero_image`).
Summing over these pairs `(g, t)` gives the recursion.

## The identity

Extending `rootedSum Q` by `rootedSum Q 0 = 0` (`rootedSum_zero`), the recursion and `w(0) = 1`
give `∑_{g=0}^{n} w(g) · rootedSum Q (n - g) = n w(n)` for every `n`. `eq_of_convolution`
evaluates `rootedSum Q m` as `(-1)^{m-1} / (Q^m - 1)`, and `sum_nonempty_eq_rootedSum`
identifies it with the sum of the statement.
