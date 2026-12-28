# Integration and finite range on the symmetric Hecke module

`packetAction` proves `PacketActionStatement`. First build a linear map from integrable tests to the bounded operators using `integratedIsometricAction`. Orbit continuity gives strong measurability, and the isometry condition implies integrability on each vector and the operator norm bound by the $L^1$ norm. Additivity and scalar compatibility follow from the corresponding rules for the Bochner integral. For the symmetric Hecke module, `HeckeDiscrete.test` supplies integrability of the underlying tests.

Compose this map with each test family. Its $L^1$ estimate makes the composition continuous in the operator norm. On each separated generator, `PureFactorsStatement` applied to the two strong integration formulas gives the elementary coefficient factorization. Now `UniformRangeStatement` and density put the images of every operator in the family in a single finite-dimensional subspace.

Corestrict each such operator to this subspace and compose with the inclusion. Finite compression gives trace class. Since the images of the test families span the module algebraically, the zero, addition and scalar rules for trace class operators give the result on every symmetric test. These same integrated operators and the common range estimates are the witnesses in the conclusion.
