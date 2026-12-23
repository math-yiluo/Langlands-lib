# Isolating coefficients at a fixed infinitesimal character

Arthur, *A stable trace formula I*, §5, pp. 76–79, uses two bases of spectral
forms and (5.6) to pass between their values. In *A stable trace formula III*,
§9, pp. 131–132, the cancellation uses independence on all tests in (a) and
on unstable tests in (b). This is a sufficient algebraic criterion for both
steps after fixing one infinitesimal character as in (9.1)–(9.2), p. 129.

`CharacterCoordinates` requires that each test see only finitely many indices
within the slice. The index set itself can be infinite. The normalization of
`test a` is value one at `a` and zero at every other index of the slice.
No unitarity hypothesis enters. `independent_of_finite` proves the required
independence if each index occurs on some test subspace where only a finite
family is visible and the restrictions of that family are linearly independent.
It restricts a vanishing series to this subspace and takes the resulting finite
linear relation. For the relative version the subspaces must lie in the indicated
set of tests.

`exists_test` separates a missing coordinate vector from the image of the
subspace by an algebraic linear functional. Its values on singletons give a
vanishing series contradicting independence on the specified subset of indices,
since all other characters vanish on this subspace. The same argument on the
whole space supplies `test`. A linear form killing the common kernel has the
same value on any two lifts. Applying it to the linear combination of single
tests with the coordinates of a given test gives `expansion`, with ordinary
complex multiplication and no conjugation. This yields `ext_iff`. In
`coeff_zero` the relative construction lets one evaluate such a form on a
lift in the subspace where it vanishes.

These lemmas require separate verification of the hypotheses for a spectral
family. In particular they assert neither finiteness at fixed radius nor a
character independence theorem for a particular endoscopic group.
