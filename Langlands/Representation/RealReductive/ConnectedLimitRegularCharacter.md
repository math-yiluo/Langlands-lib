# The regular character of an irreducible connected limit of discrete series

For a connected linear real reductive group, `IsLimitOfDiscreteSeries.exists_regularCharacterFunction` gives a regular character function for an irreducible Hilbert realization of a limit of discrete series and any Borel Haar measure on the zero group. Its trace formula holds for all test functions, including those meeting the singular set. The proof does not assume a unitary Hilbert realization or nondegeneracy of the limit. This gives the regular character used in the estimate of A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26(a), printed p. 462. For the distribution character see also printed pp. 333–334.

## Extending the regular trace formula

The compact Cartan in the limit data gives the full zero group. Equip the ambient group with its Borel structure and transport the given Haar measure along the resulting equivalence. `regularTraceRepresentative` chooses a function representing the trace distribution smoothly on the regular set, using `ConnectedLimitRegularHaar`. The trace is an invariant eigendistribution by `ConnectedLimitEigendistribution`. Applying the central eigen-equation to the Harish-Chandra Casimir gives the Casimir eigen-equation.

The local bound in `CartanCompactRegularTrace` controls the representative multiplied by the square root of the absolute regular discriminant in a neighborhood of each point. At each point where the kernel and range of the conjugation difference are complementary, `IsHarishChandraCasimirEigenDistribution.exists_localHaar_of_bound` from `HarishChandraSplitBoundExtension` therefore supplies a locally integrable Haar representative across the point. Now `regularCharacter_of_splitLocalHaar` extends to all points using conjugation and recovers the full trace identity on the zero group. `isRegularCharacterFunction_regularTraceRepresentative` states this for the original choice of regular representative restricted to the zero group.

## Uniformity from signs

`exists_bounded_character_of_exponents` assumes that every local regular trace density has `HasNonpositiveCartanExponents`. Apply this hypothesis to the same representative and use `exists_uniform_bound_of_eigendistribution` from `ConnectedLimitCartanBound`. Restricting back to the zero group gives one nonnegative bound on the regular set together with the full trace formula. This last assertion is conditional on the Cartan exponent hypothesis.
