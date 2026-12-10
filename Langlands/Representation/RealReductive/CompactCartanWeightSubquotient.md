# Compact Cartan weights in subquotients

`compactCartanWeightSpaces_of_subquotient` transports a finite compact Cartan weight basis through an invariant subspace and a surjective linear map that intertwines the Cartan actions. The inherited weight spaces span the target. For each weight, its space in the target is exactly the image of the intersection of the invariant subspace with the span of the basis vectors of that weight.

The proof uses elementary interpolation. For a proposed weight and each other basis weight, choose a Cartan element that separates the two evaluations. The operator `weightFilter` multiplies the normalized linear factors in the corresponding Cartan operators. It fixes the proposed weight and kills the other basis weights. The products commute with the inclusion and quotient maps because each factor does. Over the distinct basis weights, the products sum to the identity, as verified on the original basis.
