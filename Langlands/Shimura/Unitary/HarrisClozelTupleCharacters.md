# Characters of tuples of spherical tests

`tupleCharacter` multiplies the values of the rational level characters at all completions above one prime. It determines the individual characters and has norm bounded by the product of any bounds for their values. If the factor characters take inversion to conjugation, then the tuple character has the same property.

`transferredTupleCharacter` instead evaluates a unitary corner character on the spherical transfer of the external product. This is multiplicative and takes inversion to conjugation at an unramified prime when the corner character respects star. Equality of the two tuple characters implies equality of their values on each standard test supported at one completion, as expressed by `standard_value_of_tuple_eq`.

## Origin and proof

The product character is multiplicative by the finite product formula and recovers any one factor by setting the others to the unit. The norm and conjugation formulas also pass through finite products. The standard test of index zero is the level unit by the formula for the diagonal double coset. Thus `completionStandard` uses the unit at all other completions. On the unitary side multiplicativity follows from `completionProductHom` and the ring homomorphism `transferCharacter`. Its conjugation formula combines `completionProduct_inv` and `transferCharacter_inv`.
