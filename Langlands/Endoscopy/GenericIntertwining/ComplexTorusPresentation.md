# Tempered presentation in torus coordinates

`temperedFlagPresentation` derives unitary equivalence to normalized induction
from the character embedding in `TemperedMinimalEmbedding`. It applies to a
complete flag of an inner-type real reductive matrix group when every cuspidal
pair is minimal, the split diagonal entries are real, and the Levi admits the
specified continuous surjective parametrization by a product of complex
multiplicative groups. The target principal series must be irreducible for
unitary data. The complete flag gives commutativity of the zero Levi and
minimality. Irreducibility makes the resulting intertwining linear isometry
surjective.

The coordinate step `exists_unitary_flag_data` uses the unitary full Levi
character extending both the zero Levi character and the exponential of the
split functional. After pullback to the torus, `exists_unitary_data_product`
restricts the character to one coordinate at a time, applies
`complexCharacterData` and multiplies back using the single-coordinate
factorization. The prescribed row identities recover the zero Levi character.
For the split part the same rows of the matrix exponential give positive
real exponentials. Evaluation of a complex character there multiplies its
exponent by two under the chosen norm convention. Finally, equality of the
exponentials of two real-linear functionals on the entire split part implies
equality of the functionals by differentiation along each real line at zero.
