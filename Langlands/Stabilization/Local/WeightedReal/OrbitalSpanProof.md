# Proof of descent to the span of orbital integrals

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalSpanProof` proves
`SpanDescentStatement` from
`Langlands.Stabilization.Local.WeightedReal.OrbitalSpan` as the theorem
`spanDescent`.

## Relations among the values

`linearCombination_eq_zero_of_spanDescent`: under the hypotheses of the
statement, every finitely supported `l : T →₀ ℂ` with
`∑_t l t • O t = 0` also has `∑_t l t • J t = 0`.

The proof regards `r` as a setoid and picks a representative `rep t` of the
class of each index (`Quotient.out`). The conjugation hypothesis gives a
scalar `κ t` with `O t = κ t • O (rep t)` and `J t = κ t • J (rep t)`. The
relation is regrouped over the finite set `R` of representatives of the
support of `l`, with coefficients `b u = ∑_{rep t = u} l t κ t`
(`Finset.sum_fiberwise_of_maps_to`). Then `∑_{u ∈ R} b u • O u` equals the
original combination of the `O t`, and the same regrouping holds for `J`.
Distinct representatives are not related, so independence gives
`b u • O u = 0` for each `u ∈ R`. Then either `b u = 0` or `O u = 0`, and in
the second case `J u = 0` by the vanishing hypothesis. Hence every
`b u • J u` is zero, and so is the regrouped combination of the `J t`.

## The descended map

`spanDescent`: write `lcO` and `lcJ` for the linear combination maps
`(T →₀ ℂ) → P` and `(T →₀ ℂ) → Q` of `O` and `J`. By the lemma,
`ker lcO ≤ ker lcJ`. The range of `lcO` is `orbitalSpan O`
(`Finsupp.range_linearCombination`). The map `L` is the composite of the
identification `orbitalSpan O = range lcO`, the inverse of the first
isomorphism theorem `(T →₀ ℂ) ⧸ ker lcO ≃ range lcO`, and the map induced by
`lcJ` on the quotient (`Submodule.liftQ`). It sends `O t`, the image of
`Finsupp.single t 1`, to `J t`.

Uniqueness: two linear maps on `orbitalSpan O` that agree on all `O t` agree
on a spanning set of the span (`Submodule.span_span_coe_preimage`), hence
are equal (`LinearMap.ext_on`).
