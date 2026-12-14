# Nondegenerate limits from strict regular seeds

`RealReductiveGroup.HasStrictRegularSeeds` asks for a discrete series at each
regular Harish-Chandra parameter on a compact Cartan, for the chamber defined
by that parameter and some Haar measure on the zero group. Its canonical
Harish-Chandra module must have the specified scalar centre action, the
lowest compact type of `IsFullSliceRegularSeed`, and the strict inequalities
on minimal parabolic coinvariants of `GKModule.HasStrictCoinvariants`.

For a connected group of split rank at most one,
`exists_unitaryLimitOfDiscreteSeries_of_strictRegularSeed` needs just one
such seed, at $\lambda+2\rho$ for a dominant nondegenerate $\lambda$ with
$\lambda-\rho$ analytically integral. It produces an irreducible unitary
limit at $\lambda$ in the given chamber. The argument also applies if
$\lambda$ is regular.

The compact Cartan makes the zero group the full group, hence the seed is
unitary. Its canonical module is irreducible, admissible and finitely
generated. The shift is regular with the given positive system, and the two
parameters are imaginary on the compact Cartan. Choose the finite-dimensional
factor of lowest weight $-2\rho$ with the compatible Cartan involution and
identify its Lie action with the canonical action. The square of the scalar
on the lowest line is one, so this scalar is nonzero.

The regular shift gives uniform Cartan data for the return translation by
the finite dual and the subsequent translation back. Proportionality of
characters, through `HasUniformCartanRoundTripData.hasPrimaryHilbertRoundTrips`,
gives the primary property on Hilbert models. The finite dual equivalence
transfers this to the algebraic round trips. Combined with multiplicity one
of the translated lowest compact type, this proves irreducibility. The
finite-dimensional trace data and the strict source inequalities now give
unitarizability by `FiniteDimensionalCartanTraceData.isUnitarizable_translation`.
The globalization in `exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips`
then yields the required limit.

`nondegenerateLimitExistenceRankOne_of_strictRegularSeeds` applies this result
at each prescribed singular parameter, using
`regularHarishChandraParameter_add_two_rho` to select the seed. It assumes
`HasStrictRegularSeeds` under the connectedness and rank hypotheses.
