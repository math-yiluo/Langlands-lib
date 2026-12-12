# Transport of shifted Verma central scalars

`WeightBasis.mapLieEquiv` transports the adjoint weight basis between
Cartan subalgebras carried into one another by a complex Lie
equivalence. The weights are pulled back by the inverse equivalence
of the Cartans. Membership in the weight spaces, real regularity,
and the positive-root half sum follow from this formula.

The transport of an unshifted Verma scalar uses a nonzero
highest-weight vector in the source Verma quotient. Composing its
action with the inverse Lie equivalence preserves the highest-weight
equations with the transported positive subalgebra and weight.
The lift to the enveloping algebra commutes with transport, so
comparison at the same nonzero vector identifies the two scalars.

`WeightBasis.shiftedVermaCentralCharacter_mapLieEquiv` then
compares the scalar at a Harish-Chandra parameter in arbitrary
chambers on the two Cartans. The transported half sum gives the
identity for corresponding chambers. Weight basis independence
and `WeightBasis.highestWeightVermaCentralCharacter_shift_eq`
allow the chamber and weight basis on the target to be chosen
independently. This is the naturality of the shifted Verma
construction used in `CartanVermaCenter`.
