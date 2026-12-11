# Untwisting a selected tensor expansion

`KPSelectedFlatTensorTransferStatement` concerns a section with a selected
factor and normalized tail functions. Suppose its flat values on tuples
that are the identity outside the selected places are given by a finite
sum of products of one-place functions, with a common scalar. Then the
untwisted section has a selected tensor expansion with the same tails.
Each local factor is divided by its local height, and the common scalar
multiplies each coefficient.

The proof restricts a tuple to the selected places. The omitted factors
evaluate to one on the restriction, so the value determines the selected
factor. The adelic height on the restriction is the product of the
selected local heights by `borelIwasawaHeightCharacter_coverMap_eq_finprod`.
These heights are exponentials and are nonzero. Distributing the inverse
height through the sum gives the formula at an arbitrary restricted tuple.
