# Proof of existence and recognition of parameter sums

`parameterSum` first uses `Realizes.character_eq` for necessity. Evaluating the character equality at the identity gives equality of degrees.

For existence, enumerate the occurrences in the multiset by a finite ordinal. Summing their degrees counts the elements of the disjoint union of the basis sets. A bijection from this union to the prescribed basis allows `directSumL` to form the sum. Its intertwining matrix in `Realizes` is the identity.

For sufficiency of the character equality, first recover the degree and form this direct sum. Complete reducibility and `class_eq_of_character_eq` give an invertible intertwiner between the given representation and the sum. Composing with the realization of the sum gives the required presentation.
