# Factorization along opposite rays

The argument is a group-theoretic consequence of multiplicativity of relative
indices. It is motivated by the double coset index in `FacetHeckeFormula`.
A line of translates of an alcove fixer should have multiplicative indices
when separating walls are crossed in order. The result here is conditional
on that property and applies to any family of closed subgroups with compact
middle group.

Write `[A : B]` for `[A : A ∩ B]` in this discussion. For three groups in
order `A, B, C`, suppose `[A : C] = [A : B] [B : C]` with both factors
finite. Inserting the intersection of all three shows

`[A : C] ≤ [A : B ∩ C] = [A : B] [A ∩ B : C] ≤ [A : B] [B : C]`.

`middle_index` and `ends_le_middle` use equality to give
`[A ∩ B : C] = [B : C]` and `A ∩ C ≤ B`. The natural injection of the
left cosets from `A ∩ B` into those from `B`, modulo intersection with `C`,
is therefore surjective. `factor_middle` chooses a representative `a` in
`A ∩ B` so that `a⁻¹ g ∈ C` for a given `g ∈ B`.

`factor` takes `A = H(-n)`, `B = H(0)` and `C = H(n)`. The possible first
factors form nonempty closed sets in `B`. They decrease with `n` by
`ends_le_middle` on each half of the line. Compactness gives a single first
factor that works at all distances, hence the required factorization.

`factor_conj` applies this to the conjugates of a compact open subgroup
`I` by integer powers of `x`. Conjugating two subgroups back by the
smaller power identifies their relative index with the index at `I` for
the nonnegative difference. Openness and compactness give finiteness.
The resulting factors stay in `I` under conjugation by all nonnegative
powers of `x` and of its inverse, respectively.

In `move_to_ray` suppose successive forward conjugates of the first factor
agree modulo a closed subgroup `A`. By the `n`th step this conjugate also
remains in the compact subgroup for the first `n` backward steps. The
corresponding decreasing closed sets in its fixed coset modulo `A` have
nonempty intersection. Combining a point in the intersection with the
second factor gives a factorization of the original element as an element
of `A` times an element that stays in the subgroup under all backward steps.
