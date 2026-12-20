# Weak lifting including a supercuspidal place

`KPTraceCoverData.HasSelectingCuspPair` requires a detecting pair at the
supercuspidal test place $a$ for every irreducible admissible model of the
ordinary component there. The auxiliary place is $b$. The covered central
average must satisfy `IsLiftCoefficient` for the given source and full
central character.

`HasCuspidalTarget.selectingCuspPair` assumes distinct places, compatible
central characters and an ordinary realization with the given character
and trivial split-centre action. The completion identifications preserve
the ground field and are continuous in both directions. Given a
supercuspidal model with a quasicuspidal fixed-centre target at $a$,
`detectingLocalPairWith_of_cuspidal` yields a pair for that model. Its
covered average is an inverse coefficient of the target. Any other
irreducible model is equivalent to the first by local component uniqueness.
Equality of their character distributions preserves the nonzero trace,
so the same pair works.

`exists_weakLiftAtCusp_of_finiteCharacterLifts` applies in rank at least two
over a totally complex field, with the trace cover data and a finite nonzero
invariant quotient measure. In addition to the preceding global assumptions
the realization is spherical at infinity, has irreducible metic witnesses at
each finite place, is supercuspidal at $a$ and essentially square-integrable
at $b$. Assume `HasFiniteCharacterLifts`. A single discrete genuine
submodule with the specified central action then lifts at $a$ and at all
but finitely many finite places.

The proof chooses the local targets. `IsFixedCentreTarget.cuspidal` gives
the hypotheses for a selecting pair at $a$. At each other place,
`detectingLocalPair_of_ne` provides the required detection, including the
elliptic support condition at $b$. Apply `exists_weakLiftOn_of_pairs` to
the singleton $\{a\}$. The coefficient condition at $a$ forces the
nonzero summand of the trace expansion to have the required local lift.

`exists_weakLiftAtCusp_of_irreducibleMetic` assumes covering degree greater
than two. A primitive root of unity forces total complexity, and
`finiteCharacterLifts_of_irreducibleMetic` obtains the local targets under
`KPIrreducibleMeticLocalComponentLiftStatement`. This local theorem is an
assumption. Neither assertion supplies matching at every remaining place
or uniqueness of the discrete submodule.
