# Infinitesimal characters at the Harris real places

The matrix summand at one real place has a commuting complement in the
complexified Harris Lie algebra. The map `harrisLowerPlaceLie` includes
this summand after reversing the row and column indices.
`harrisLowerPlaceCenter` carries the centre of its enveloping algebra
into the full Harris enveloping centre by `centerMapOfComplement`.

The contragredient coefficient has a highest-weight vector with respect
to upper triangular order. Reversing indices makes this vector a lower
highest-weight vector at each place with the reversed diagonal weight.
`harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply` uses
`VermaShifted.character_action` to evaluate the place centre on that vector
in the restricted matrix action. The packet condition gives the same scalar
for the coefficient and the packet representation on the full centre.
Evaluating on the nonzero highest-weight vector therefore identifies the
packet scalar with the lower Verma character.

The character comparison `VermaShifted.character_eq_iff` uses permutations
of the coordinates obtained by adding the zero-based index in lower order.
The sum of an index and its reverse is \(n-1\). Subtracting \((n-1)/2\)
therefore converts the lower shift of the reversed weight into the
half-sum shift `harrisShiftedWeight`. This gives the permutation criterion
in `character_eq_harrisShiftedWeight_iff`.
