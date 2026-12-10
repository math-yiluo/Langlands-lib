# Proof of the weight inequality for the Dirac inequality on `GL_n(ℂ)`

`Langlands/Representation/RealReductive/DiracWeightInequalityProof.lean` proves
`Langlands.RealReductive.Dirac.DiracWeightInequalityStatement`
(`Langlands/Representation/RealReductive/DiracWeightInequalityStatement.lean`) as the theorem
`Langlands.RealReductive.Dirac.diracWeightInequality`.

## Notation

`λ : Fin n → ℝ` satisfies `λ_i - λ_j ≥ 2(j - i)` for `i < j`, `x ≠ 1` is a permutation,
and `μ_i = λ_i + λ_{x(i)}`. The permutation `σ` makes `η_p = μ_{σ p}` decreasing, and `τ`
makes `(η - ρ)_{τ p}` decreasing. The vector to be bounded is
`v_p = μ_{σ(τ p)} - ρ_{τ p} + ρ_p`, the decreasing rearrangement of `η - ρ` plus `ρ`, and it is
compared with `b_p = 2λ_p`.

Indices start at `0`. `seg n k` is the initial segment `{p | p < k}` of `Fin n`. For
`J ⊆ Fin n`, `lowerPairs J = ∑_{b ∈ J} #{a < b | a ∉ J}` counts the pairs `a < b` with
`a ∉ J` and `b ∈ J`.

## Combinatorial lemmas (namespace `WeightInequality`)

- `sum_val_eq`: `∑_{j ∈ J} j = (0 + 1 + ⋯ + (|J| - 1)) + lowerPairs J`. This is proved by
  induction on `J`, adding a new largest element each time (`Finset.induction_on_max`).
- `card_seg`, `lowerPairs_seg`, `sum_val_seg`: `seg n k` has `k` elements for `k ≤ n` and no
  lower pairs.
- `eq_seg_of_lowerPairs_eq_zero`: a `k`-element subset without lower pairs is `seg n k`. It
  is closed downwards, and an element `b ≥ k` would force at least `b + 1 > k` elements.
- `sum_le_sum_seg`: for antitone `f`, `∑_{j ∈ J} f(j) ≤ ∑_{p < |J|} f(p)`. The elements of
  `seg \ J` lie below the elements of `J \ seg`, and these two sets have the same size.
  Comparing both sums with `f(|J| - 1)` gives the claim.
- `abel_sum`: summation by parts on `range (m + 1)`.
- `sum_sq_lt_of_partialSums` (strict Schur convexity): let `v` be antitone and let the
  entries of `b` decrease by at least `4` from one index to the next. Suppose every initial
  partial sum `C_k = ∑_{p<k}(b_p - v_p)` is `≥ 0`, `C_n = 0`, and `C_{k₀} ≥ 1` for some `k₀`.
  Then `∑ b_p² - ∑ v_p² = ∑_p (b_p - v_p)(b_p + v_p) = ∑_{1 ≤ k < n} C_k (s_{k-1} - s_k)` with
  `s = b + v` and `s_{k-1} - s_k ≥ 4`. So the difference is at least `4 C_{k₀} > 0`. The
  sums over `Fin n` are moved to `ℕ` by extending by zero (`ext`).

## The partial sum bound

Fix `k ≤ n`. Put `R = seg n k`, `P = τ(R)` and `I = σ(P)`, all with `k` elements.

1. Since `ρ_q = (n-1)/2 - q`,
   `∑_{p ∈ R} v_p = ∑_{i ∈ I} μ_i + ∑_{q ∈ P} q - ∑_{p ∈ R} p = ∑_{i ∈ I} μ_i + lowerPairs P`,
   using `sum_val_eq` twice.
2. `f(p) = λ_p + 2p` is antitone by the gap hypothesis. For every `k`-element `J`,
   `sum_le_sum_seg` and `sum_val_eq` give `∑_{j ∈ J} λ_j + 2 lowerPairs J ≤ ∑_{p ∈ R} λ_p`.
   Applying this to `J = I` and `J = x(I)`:
   `∑_{i ∈ I} μ_i + 2 lowerPairs I + 2 lowerPairs x(I) ≤ 2 ∑_{p ∈ R} λ_p`.
3. `lowerPairs P ≤ lowerPairs I + lowerPairs x(I)`. Take a lower pair `q' < q` of `P`. Since
   `η` is decreasing, `μ_{σ q'} ≥ μ_{σ q}`, so `σ` maps it to a pair `(j, i)` with `j ∉ I`,
   `i ∈ I` and `μ_j ≥ μ_i`. If `j < i`, this is a lower pair of `I`. Otherwise `j > i`, so
   `λ_j < λ_i`, and then `μ_j ≥ μ_i` forces `λ_{x(j)} > λ_{x(i)}`, that is `x(j) < x(i)`; so
   `(x(j), x(i))` is a lower pair of `x(I)`. All the maps involved are injective.

Together: `∑_{p<k} v_p + lowerPairs I + lowerPairs x(I) ≤ ∑_{p<k} 2λ_p`.

## Conclusion

- The total sums agree: `∑ v = ∑ μ = 2 ∑ λ`, because `σ`, `τ` and `x` are permutations.
- `v` is antitone, being the sum of the antitone rearrangement of `η - ρ` and of `ρ`. The
  entries of `2λ` decrease by at least `4`.
- `x ≠ 1` fails to preserve some initial segment `seg n k₀`. Otherwise `x(p) = p` for every
  `p`, by comparing `seg n p` and `seg n (p + 1)`. For this `k₀`, if both `lowerPairs I` and
  `lowerPairs x(I)` vanished, then `I = seg n k₀ = x(I)` by `eq_seg_of_lowerPairs_eq_zero`,
  a contradiction. So the partial sum at `k₀` drops by at least `1`.

`sum_sq_lt_of_partialSums` then gives `∑_p v_p² < ∑_p (2λ_p)²`.

The argument proves more than the statement asks: `dom(η - ρ) + ρ` is majorized by `2λ`.
The gap hypothesis `≥ 2` enters through the antitonicity of `λ_p + 2p` (step 2). That step
makes the bound strict at `k₀`, and also handles the extra `lowerPairs P` coming from the
rearrangement.
