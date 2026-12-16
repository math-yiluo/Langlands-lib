# The last standard coefficient of a tame parameter

`kpScalarPowerOperator` is the action of the central scalar power lift on the full representation space. The last standard test uses its restriction to fixed vectors.

`kpCoverStandardParameter_last` computes the elementary coefficient of degree equal to the rank for a representation with a one-dimensional fixed space. If the scalar power lift of the chosen element acts by a scalar, that scalar is the coefficient. The argument applies to any nonzero field element in the standard tests.

The computation combines `standardHeckeScalar_last` with `kpCoverStandardParameter_spec`. By `kpCoverStandardTest_last` the test is the normalized double coset of the scalar power lift. This element is central and hence normalizes the level. On a nonzero fixed vector, `Hecke.doubleCosetOperator_coe_of_mem_normalizer` computes the action by the group element, while `cornerAction_eq_distribution_smul` computes it by the character. Cancelling the vector identifies the scalars.

`KPTraceCoverData.tameParameter_last` applies this calculation to a genuine discrete summand with a nonzero vector fixed by the tame splitting. It uses `exists_tameTraceModel` to realize the spherical parameter on an irreducible local model with a fixed line and `kpLocalSphericalParameter_eq` to compare the two parameters. A nonzero intertwiner into the summand is injective by irreducibility, so the given scalar action on the summand holds on the local representation as well.
