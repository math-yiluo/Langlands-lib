# Compact subgroups and finite vectors for the Harris similitude group

For the real similitude realization of Kottwitz's group, the Cartan involution
inverts the multiplier. A fixed point therefore belongs to the subgroup on
which the square of the multiplier is one. The compact factor of the Harris
stabilizer has multiplier one and commutes with the image of the complex
homomorphism. The Cartan formula then shows that this factor is fixed pointwise.
See Kottwitz, *Points on Some Shimura Varieties over Finite Fields*, §4,
pp. 385–386, for the real similitude construction.

The inclusion of the compact factor into this Cartan fixed subgroup preserves
finite vectors by `finitePart_eq_of_normOneCompactStabilizer_le`. This result
uses the multiplier to control the index, including the case of multiplier
minus one. When the positive real scalars act by a character, removing the
positive scalar from an element of the full Harris stabilizer changes each
orbit vector only by a scalar. The two orbit spans are then equal. Together
these comparisons give `finitePart_harrisSimilitude_eq`.
