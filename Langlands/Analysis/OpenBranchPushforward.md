# Pushforward through local branches on an open set

`Langlands.Analysis.map_restrict_eq_smul_of_locally` is a version of
`Langlands.Analysis.map_eq_smul_restrict_range_of_locally` (module
`Langlands.Analysis.CountableBranchPushforward`) that works on an open subset of the
source instead of the whole source.

## Statement

Let `X` be a second-countable topological space whose open sets are measurable, let `Y` be
a measurable space, and let `p : X → Y` be measurable. Let `μ` be a measure on `X`, `ν` a
measure on `Y`, and `S ⊆ X` an open set. Assume:

- every point `x ∈ S` has an open neighbourhood `s` (not required to lie in `S`) such that
  `z ↦ p z` is a measurable embedding of the subtype `s` into `Y` and
  `(μ.restrict s).map p = ν.restrict (p '' s)`;
- for a natural number `d > 0`, every `y ∈ p '' S` has exactly `d` preimages in `S`
  (`Nat.card {x // x ∈ S ∧ p x = y} = d`).

Then `(μ.restrict S).map p = d • ν.restrict (p '' S)`.

## Proof

The proof applies `map_eq_smul_restrict_range_of_locally` to the subtype `S` with the
measure `μ.comap Subtype.val` and the map `p ∘ Subtype.val`. The subtype is second countable,
hence Lindelöf, and the inclusion `S → X` is a measurable embedding because `S` is open, so
`(μ.comap Subtype.val).map Subtype.val = μ.restrict S` and pushing forward along `p`
rewrites the left-hand side.

For a point of `S` with neighbourhood `s`, the branch on the subtype is the preimage
`s' = S ∩ s`, viewed in `S`. Injectivity and measurability of images on `s'` come from
those on `s`, since every image of a subset of `s'` is an image of a subset of `s`. For the
pushforward identity on `s'`, both sides are evaluated on a measurable `B`. Evaluating the
identity on `s` at `B ∩ p '' (s ∩ S)` gives `μ (p ⁻¹' B ∩ s ∩ S) = ν (B ∩ p '' (s ∩ S))`, by
injectivity of `p` on `s`. These are the two sides on `s'`. The fibre count on the subtype
matches the count in `S` through the evident bijection of fibres.

## Use

Weyl-type integration formulas give local branches only at regular points, which form an open
set. This lemma turns those local branches into a global identity on the regular set.
