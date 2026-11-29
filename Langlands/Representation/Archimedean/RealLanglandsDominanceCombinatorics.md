# Combinatorics of the Langlands exponent lists

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceCombinatorics`
collects the elementary facts about the list `realLanglandsExponentList ds` used to verify the
order `RealLanglandsStrictlyBelow` of
`Langlands.Representation.Archimedean.RealLanglandsConstituentDominance`. Everything is in the
namespace `Langlands.Archimedean.RealLanglandsDominance`. All results are derived: they are
finite statements about lists and sums of real numbers, written for the real block model.

## The exponent list and the position block exponents

The list `realLanglandsExponentList ds` repeats the real exponent `realBlockExponent b` of each
block `b` of `ds` by the rank of `b` (one for a character block, two for an induced block). The
function `realPositionBlockExponent ds l` of the module `RealInducedStandardBound` gives the real
exponent of the block of `ds` that contains the coordinate position `l`, and `0` past the end.

- `sum_take_eq_sum_range`: for a list `L` of reals, the sum of `L.take k` is the sum of
  `L.getD l 0` over `l < k`.
- `realLanglandsExponentList_cons` and `realLanglandsExponentList_length`: the list of
  `b :: ds` is the replicated exponent of `b` followed by the list of `ds`, and the length is
  `realRank ds`.
- `getD_realLanglandsExponentList`: the entry at the position `l` is
  `realPositionBlockExponent ds l`. Proved by induction on `ds`, splitting the first one or two
  positions of a character or induced block.
- `sum_take_realLanglandsExponentList`: the initial sum of length `k` of the exponent list is
  the sum of `realPositionBlockExponent ds l` over `l < k`.
- `realPositionBlockExponent_eq_zero`: the position block exponent vanishes from the position
  `realRank ds` on.
- `realPositionBlockExponent_anti`: if `ds` is Langlands ordered (`IsRealLanglandsOrdered`, a
  pairwise weak decrease of the real block exponents), the position block exponents weakly
  decrease on the positions below `realRank ds`. The proof is by induction on `ds`: positions
  inside the first block carry its exponent, a later position carries the exponent of a block
  of the tail (`RealTieClasses.exists_mem_realPositionBlockExponent`), which is at most the
  first exponent by the ordering.

## The concavity argument

`IsDrop N a k` says that `k` is `0`, or `N`, or a position `0 < k < N` with `a k < a (k - 1)`.

`prefix_le_of_boundaries` is the step from finitely many inequalities to all of them. Let `a`
and `b` be weakly decreasing on the positions below `N`, with the same sum over these positions.
If the initial sums satisfy `∑_{l<k} a l ≤ ∑_{l<k} b l` at every drop `0 < k < N` of `a`, then
they satisfy it for every `k ≤ N`.

The proof uses the difference `D k = ∑_{l<k} (b l - a l)`. It is nonnegative at every drop of
`a`: at `0` it is empty, at `N` it vanishes by the equal totals, and at an interior drop it is
the hypothesis. For general `k`, let `i ≤ k` be the last drop at or before `k` and `j ≥ k` the
first drop at or after `k`. On `[i, j)` the function `a` has no drop, so it is constant, equal
to `a i`. If `a i ≤ b (k - 1)`, every increment `b l - a l` with `i ≤ l < k` is nonnegative,
since `b` decreases, so `D k ≥ D i ≥ 0`. Otherwise `b (k - 1) < a i`, every increment with
`k ≤ l < j` is nonpositive, and `D k ≥ D j ≥ 0`.

`eq_of_prefix_eq`: if all initial sums of `a` and `b` up to `N` agree, then `a l = b l` for
`l < N`, by subtracting consecutive initial sums.

## Strict dominance

`realLanglandsStrictlyBelow_of` turns statements about position block exponents into the
order `RealLanglandsStrictlyBelow es ds`. Let `ds` and `es` have rank `n`, and suppose

- the sums of the position block exponents of `es` and `ds` over the positions below `n` are
  equal;
- for every `k ≤ n` the initial sum of the position block exponents of `es` up to `k` is at most
  that of `ds`;
- the position block exponents of `es` and `ds` differ at some position below `n`.

Then the three clauses of `RealLanglandsStrictlyBelow es ds` hold. The total sums of the
exponent lists are the sums over the positions below `n`, by
`sum_take_realLanglandsExponentList` and the length `n`. For `k > n` an initial sum is the
total, since the position block exponents vanish past `n`. If no initial sum were strict, all
initial sums would agree and `eq_of_prefix_eq` would make the position block exponents agree,
against the third hypothesis.
