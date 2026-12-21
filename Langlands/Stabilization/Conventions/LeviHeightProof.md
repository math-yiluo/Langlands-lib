# Proof of the Levi height comparison

`Langlands.Stabilization.Conventions.leviHeight` proves
`LeviHeightStatement` for an affine group scheme over a number field.
See [Levi heights in global character coordinates](LeviHeight.md) for
the conventions and references.

The adelic norm takes values in the units of the nonnegative reals, so
its real logarithm exponentiates to the norm. For one local coordinate,
`characterNorm_ofPlace` identifies this same norm on the one-place
insertion with the local norm. Taking logs proves `projected_eq`.

For `sum_projected`, apply `NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm`
to the finite component of the idèle obtained by evaluating the character.
The logarithm is supported on the set where the local norm differs from one.
Use this finite set in both the sum and the product over finite places.
Factor the adelic norm with `coe_characterNorm_eq_prod_localCharacterNorm`.
Each local value is nonzero, so the logarithm turns the two products and
their product into sums. This proves the comparison for every rational
character before restricting to the fixed characters.

For a fixed character, functoriality `characterLog_map` and the fixed
point equation give invariance under the automorphism. Additivity and
`characterLog_rational` give invariance under right translation by a
rational point. Pullback under the identity is the identity by
`characterRestrict_id`.

For `omitted_sum`, insert the compact subgroup at each omitted place.
Its image in the adelic group is compact, and the inserted coordinate of
$xz^{-1}$ belongs to it. `characterLog_eq_zero_on_compactSubgroup`
therefore gives zero on this element. Additivity and `projected_eq`
show that the local logarithms of $x$ and $z^{-1}$ are negatives of
one another. Sum this identity using indicators of
the complement of $S$. Split the total finite-place sum over $S$ and
its complement using the support bound proved above. Substituting the
negative complement sum gives exactly `mwFiniteLog`. In particular,
writing $L_v$ for the local logarithm at a fixed invariant character,
the resulting pairing is
$$
\sum_{w\mid\infty} L_w(x_w) + \sum_{v\in S} L_v(x_v)
- \sum_{v\nmid\infty,\ v\notin S} L_v(z_v^{-1}).
$$
