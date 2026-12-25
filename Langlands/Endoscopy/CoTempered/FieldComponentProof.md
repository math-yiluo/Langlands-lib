# Detecting a swap from the character at a single key

`fieldComponent` proves `FieldComponentStatement`. The argument compares
the two descriptions of the interchange of the special linear factors
in AGIKMS §§5–6.

First `FieldComponent.compare` tests equality of dimension-indexed
Arthur classes over the fixed field by equality of traces. Conjugation
preserves the trace. Conversely, evaluation at the identity recovers the
dimension. In this common dimension, the trace formula for the linear map
of a matrix turns the hypothesis into equality of characters.
`completeReducibility` gives semisimplicity for both representations,
so `equiv_of_character_eq` supplies an intertwining equivalence. Its
matrix gives the conjugating element in the quotient defining the class.

Apply this test to the representative of \(c\) and the swapped
representative of \(b\). The Weil coordinate equivalence is surjective,
and `M.models.trace` identifies the traces at the chosen key with the
traces in the common field. Hence the exchange equation for that key is
equivalent to `M.Swapped b c`.

For a permutation \(s\) satisfying `ExchangesAt`, apply the equivalence
to each pair \(b,s(b)\). Any other permutation with the same field
exchange then gives the same character for each image at the chosen key.
Agreement with the fixed base field implies `GroundCompatible`, so
`StarCatalogStatement` supplies injectivity of the character family
there. The permutations are equal pointwise. Substitution transports
the given component compatibility along this equality.
