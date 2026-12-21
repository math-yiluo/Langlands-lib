# The Levi parameter of a genuine inducing summand

`KPLeviParameter.of_leviSummand` concerns a proper block shape with positive
sizes summing to the ambient rank. Assume Mezo's Assumption One, compactness
of the additive adele quotient and compatible topological field identifications
of the two models of finite completions. Let `S` be a genuine irreducible
summand of the Levi quotient representation for `Q`. If `S.Induces V u`, then
`u` is a `KPLeviParameter` for `KPGenuineBlockSystem`. The hypothesis on `u`
requires the specified localized inductions almost everywhere outside `V`.

This is a deduction from `KPLeviParameter.of_blockHecke`. To supply its
compression bounds, choose the cover `C.inRank` of each block with the same
coefficient character. `fullBlockInclusion` composes the equivalence onto the
covered block with its inclusion in the covered Levi. Its restriction to the
determinant-power subgroup agrees with the map in `HasBlockHeckeBounds` by
`fullBlockEquiv_idelePower`.

For each block of size at least two, Assumption One gives both arithmetic
conditions since the size is bounded by the sum of the sizes. The gcd condition
on the scalar commutator exponent gives generation by the covered block and
its centralizer via `fullBlockFactor`. Surjectivity of the equivalence preserves
this property. The action along the inclusion is continuous by composition,
and compatibility on central coefficients gives the prescribed genuine
character. Thus `LeviSummand.genuineFactor` applies. Coprimality of the size
with the covering degree now gives the power subgroup bounds by
`powerHecke_of_factor` for the irreducible isometric summand action.
`LeviSummand.blockHeckeBounds` collects precisely these bounds. Blocks of
size one need no such bounds in `of_blockHecke`.
