# The central character of a highest-weight Verma module

The enveloping algebra antipode is involutive after applying `MulOpposite.unop`.
This follows by applying the universal property of the enveloping algebra to the
composition of two antipodes. Consequently it takes central elements to central
elements. For a split Cartan and a real-regular chamber element,
`highestWeightVermaCentralCharacter` takes the scalar of the transposed central element
modulo the mirror right ideal at the negative of the highest weight. The scalar exists
by `exists_sub_mem_vermaIdeal`.

Since the antipode of a central element commutes with every enveloping algebra element,
its scalar congruence yields scalar action on every class of the quotient. More generally,
to evaluate a central element on any highest-weight vector, transpose the enveloping algebra
before acting on that vector. The resulting linear map vanishes on the mirror ideal by its
Cartan and positive-root relations. This shows that the same scalar acts on the vector.

`WeightBasis.highestWeightVermaCentralCharacter_shift_eq` applies the Borel-independence
identity `WeightBasis.sub_mem_vermaIdeal_rho` to the transposed central element. It compares
the highest weights obtained by subtracting the half-sum of positive roots in each chamber
from a fixed parameter.
