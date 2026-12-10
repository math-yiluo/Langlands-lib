# Building Speh blocks by merges and unlinked exchanges

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunCombinatorics`.

This module is the combinatorial part of the surjectivity argument in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.8, Lemma (ii), pp. 634–638. The argument is
organized differently from MW's claims (2)–(4), but uses the same two operations. A member
`δ[b+1]` is merged into a block `J(δ, a, b)` just after it (MW's `N2`). Two adjacent
blocks whose triples are not linked are exchanged (MW §I.6.3 (ii)).

## Data

`SegmentData m` describes `m` segments. Segment `i` has the members `j = 0, …, k i` with
real exponents `top i - j`. `t i` is the half-length parameter of its square-integrable
block (`2 t i ∈ ℤ`), and `SameLine` is a symmetric relation for condition (1) of MW §I.6.3.
An item (a segment run) `(i, lo, hi)` stands for the members `lo, …, hi` of segment `i`. Its real interval
is `[lower, upper] = [top i - hi, top i - lo]`.

- `Linked x y` is MW's definition of linked triples (§I.6.3, p. 622): `SameLine`, the
  congruence `a - a' ≡ t - t' (mod ℤ)`, and condition (3)(i) or (3)(ii).
- `Dominates x y` is MW's order `[a, b] ≥ [a', b']`: `b > b'`, or `b = b'` and `a ≥ a'`.
- `Move` is one step on lists of items. `merge` replaces `(i, lo, lo), (i, lo+1, hi)` by
  `(i, lo, hi)`; `swap` exchanges two adjacent items `x, y` of different segments (`x.1 ≠ y.1`) with `¬ Linked x y`.
  `Reachable` is the reflexive-transitive closure.
- `HypP c O` is hypothesis (P) of MW §I.8 for an order `O` of the items
  `full c i = (i, c i, k i)`: for `i` before `j`, not linked or `i` dominates `j`.

## Results

- `linked_symm`: linkedness is symmetric. `not_linked_of_eq`: items with the same real
  interval are not linked.
- `half_integer_bound`, `one_le_of_half_integer`: if `e + δ ∈ ℤ` and `2δ ∈ ℤ`, then
  `0 < e < 1` forces `e ≤ |δ|`, and `e > |δ|` forces `e ≥ 1`.
- `shorten_P`: let `x` be the most dominant item (largest `upper`, then largest `lower`) and
  `x'` the item obtained by removing its top member. Then for every other item `y`, `x'` and
  `y` are not linked or `x'` dominates `y`. If `upper y` is strictly between `upper x - 1`
  and `upper x`, the congruence makes the difference `1/2` and `|t - t'| ≥ 1/2`, which
  contradicts (3)(ii).
- `not_linked_of_P`: the most dominant item is not linked with an item `y` placed before it
  under (P). Either they are not linked, or `y` dominates it, and then both have the same
  interval.
- `not_linked_or_dominates_of_center` (MW §I.10, p. 639): if the center of `x` is more than
  the center of `y` minus `1`, then `x` and `y` are not linked or `x` dominates `y`. If `y`
  were the larger linked triple, both of its ends would exceed those of `x` by at least `1`.
- `exists_reachable`: for remaining members `c i, …, k i` and an order `O` of the remaining
  segments satisfying (P), there is a list `S` of all remaining members such that:
  - the real exponents along `S` decrease weakly (`List.Pairwise`);
  - the full items in the order `O` are reachable from the single members of `S`.

## Proof of `exists_reachable`

Induction on the number of remaining members. Let `d` be the most dominant remaining segment
(largest upper end, then largest lower end), and let `μ = (d, c d)` be its top member. Its
exponent is the largest among the remaining members. Remove `μ`, and order the remaining
segments as `d` first (if anything of it is left), then the others in the order `O`. By
`shorten_P` this order satisfies (P). Induction gives a list `S'` and a sequence of moves to
`full d', others`. Put `S = μ :: S'`. The moves of `S'` are performed after `μ`
(`Reachable.cons`). Then `μ` is merged into the shortened block of `d`. Finally the full
block of `d` is moved to the right past the blocks that precede `d` in `O`
(`reachable_bubble`), which it is not linked with by `not_linked_of_P`.
