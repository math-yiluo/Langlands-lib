# Determination of the Levi coefficient by a single test

`HasLeviCoefficientTest` asks for one source function at each parameter in a right half-plane on which Shahidi's equation (0.3) holds and the source Jacquet value is nonzero. The proposed rational coefficient must be regular there. The function can depend on the parameter.

`hasLeviCoefficientTest_of_map` takes a coefficient for the first block and a representation mapping into the second block, with the functional pulled back along the map. The induced map on the two slots sends the nonvanishing test to a source function. The weak integral commutes with the map and both scalar Jacquet integrands are unchanged.

`leviCoefficientFor_of_singleTest` assumes inducing data of Whittaker type, central characters, a rational presentation of the exchange and a single test as above. It proves the full coefficient relation for the specified nonzero Whittaker functionals. This extends the method of `LeviLocalCoefficientExistenceProof` to situations where the coefficient is already known on a smaller family.

The balanced source is of Whittaker type by twisting and two-block induction. The normalized two-block Jacquet functional computes the stabilized source values. Reversing the factors and parameter gives the target functional, with the standard character transported across the rank equality. On the intersection of the two right half-planes, the presentation provides the integral operator with the required sign. By uniqueness on the source, the composite of this operator with the target functional is a scalar times the source functional. Evaluating on the test and cancelling its nonzero value identifies the scalar as the reciprocal of the given coefficient. The equation follows on every section.
