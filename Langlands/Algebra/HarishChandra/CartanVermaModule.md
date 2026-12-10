# The PBW basis of a highest-weight Verma module

The quotient `U ⧸ vermaIdeal H X (-ν)` carries the left action `highestWeightVermaAction`.
The minus sign in the parameter comes from the antipode. The action of a Lie generator is
right multiplication by its negative, as expressed by `highestWeightVermaAction_ι_mk`.

For a `SortedWeightBasis` of the abelian subalgebra `H`, the PBW projection from
`VermaProjection` takes values in the span of monomials in negative letters. It fixes that
span and vanishes on the mirror Verma ideal. Every enveloping algebra element is congruent
to its projection. These properties give `negativeSpanEquivVerma`, which restricts the
quotient map to a linear equivalence. Transporting the restricted PBW basis through it gives
`highestWeightVermaBasis`.

To compute the action of a Cartan element on a basis vector, commute the Cartan generator
past the ordered monomial and use `cartan_mul_mem_vermaIdeal`. The commutator contributes
the sum of the letters' weights. The Cartan relation contributes the highest weight `ν`.
This gives the weight formula `highestWeightVermaBasis_weight`.
