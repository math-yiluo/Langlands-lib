# Spherical tests for words in the standard operators

`kpSatakeEvaluation` chooses the spherical algebra character of the given linear parameter using `satakeCharacter`. Its value on each standard generator is the corresponding standard Hecke scalar, as recorded by `kpSatakeEvaluation_spec`.

## A common test

`exists_kpSphericalWordTest` treats a list of triples consisting of a place, a generator index, and a Boolean prescribing complex conjugation. For any finite set containing the places of this list, it supplies one array of spherical tests on which the product of the character values is the word value for **every** system of unitarizable parameters.

The empty word uses units. For a new letter one multiplies the test at its place on the left by the indicated generator or its adjoint and leaves every other factor unchanged. The contribution of the new array reduces to this one place by multiplicativity and the unit law. For the adjoint, `KPUnitarySatakeParameter.bound_star` gives the required conjugation. This argument allows repeated occurrences of a place.

## Application to trace sums

`summable_kpSatakeEvaluation` uses the Haar integral of the absolute value of each test as the uniform bound on its evaluation at unitarizable parameters. The product of these bounds times the absolute value of the coefficient dominates the weighted summand. Unitarizability is required only on the support of the coefficients.

`KPSphericalCuspidalFamily.SupportedWordComparison.of_sphericalTests` assumes three summable coefficient families, unitarizable parameters at the good places on their supports, and the lift and block identifications of `SupportedWordComparison`. It assumes the equality of the covering sum plus the correction with the linear sum for every finite product of spherical tests evaluated by `kpSatakeEvaluation`. The bound on a standard test gives the uniform scalar bound. Taking the finite set of places occurring in a word gives a common test for all three families. Each weighted summand is unchanged by replacing this test with the word, even at indices with coefficient zero. Absolute convergence and the assumed equality now give the required three `HasSum` assertions.

The argument uses the linear spherical algebra throughout. It does not assert that every parameter obtained by transfer from the covering group is unitarizable or prove the equality of the global trace sums.
