# The groups determined by a simple character on an order

For a level-zero simple character, `characterNormalizer_eq_simpleJOne_mul`
uses `simpleCharacterIntertwining` to express the normalizer of the
subgroup–character pair as the product of `J¹` and the relative order
normalizer. The outer factor in the intertwining theorem lies in `J¹`,
and `J¹` lies in the character normalizer. Inside the order units, the
relative normalizer factor lies in the relative unit group. This gives
`simpleJ_eq_unit_inf_characterNormalizer`. The opening of the proof of
BK94 (3.4), printed p. 124, uses this characterization of `J` and then
recovers `J¹` as `J ∩ U¹(𝔄)`. The Lean proof of the intersection formula,
`simpleJOne_eq_unit_inf`, uses the simple-stratum group formulas.

`simpleJ_eq_conjugate_of_characterPair_eq` applies the characterization
when the orders agree and the pairs are conjugate by an order unit `u`.
In the `CharacterPair.conj u` convention the subgroup is carried by
`j ↦ u⁻¹ju`. `simpleJ_eq_of_characterPair_eq` uses equality of the pairs
to identify both `J` and `J¹` in the two presentations.

The source is Bushnell–Kutzko (1993), (3.3.17), printed p. 112, used
as in Bushnell–Kutzko, *Simple types in GL(N): computing conjugacy
classes* (1994), proof of (3.4), printed p. 124.
