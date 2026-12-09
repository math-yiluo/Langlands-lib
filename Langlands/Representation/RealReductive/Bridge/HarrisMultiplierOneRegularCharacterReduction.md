# Regular characters of multiplier-one Harris summands

`HarrisMultiplierOneRegularCharacterReductionStatement` is the implication from
`HarishChandraRegularCharacterStatement` to `HarrisMultiplierOneRegularCharacterStatement`.
Its analytic input is the regular character consequence of Harish-Chandra's regularity
theorem for invariant eigendistributions, stated in Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 10.36, p. 372.

The proof uses the open multiplier-one subgroup `U = normOneUnitary D.rationalInvolution`
of the norm-one group. `normOneUnitaryKernelEquiv` identifies `U` with the Harris
multiplier kernel. The open-subgroup Lie group structure makes `U` a group of
Harish-Chandra class and carries Harris regular semisimple points into the regular
set under the inverse equivalence.

The summand action is pulled back to `U` on the Hilbert closure of the given
compact-finite submodule. Surjectivity of the group equivalence transfers
irreducibility. The maximal compact subgroup in `U` corresponds to
`harrisCompactFactor`. Composing a compact intertwiner with the inclusion of the
Hilbert closure injects its intertwiner space into the ambient representation's
finite-dimensional intertwiner space, which gives admissibility.

The two pullbacks of the norm-one Haar measure, to `U` and to the multiplier kernel,
are related by the measure-preserving equivalence. A Harris test restricts to a
smooth compactly supported test on `U`, using that `U` is closed in the norm-one
group. The character function on `U` is composed with the inverse equivalence.
Change of variables transports its test integrals and the vector-valued integrals
of the action. The trace-class operator and its trace then give the required
`ClozelRealPlace.HasTrace` identity.
