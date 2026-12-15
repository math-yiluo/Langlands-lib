# Existence of nondegenerate limits of discrete series

`nondegenerateLimitExistence` proves the prescribed-parameter existence
assertion for a connected group with a compact Cartan. See Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 12.26 and
Corollary 12.27, printed pp. 460–461. The construction follows the
translation argument of `NondegenerateLimitFromStrictSeeds` with a
stronger estimate on the regular representation that applies in every rank.

The shift $\lambda+2\rho$ is regular and determines the given positive
system. Apply `compactCartanFundamentalSeries` and
`exists_blattnerModel_with_dominantJacquetDirections` at this shift.
Transfer the model to the desired universe by finite generation and
realize it as a discrete series by `IsBlattnerModel.exists_strictRegularSeed`
with `blattnerCartanTrace`. The direction estimate passes to its
Harish-Chandra module through both equivalences.

Choose the finite-dimensional representation with lowest weight $-2\rho$
and the compatible involution. The uniform Cartan identities at the regular
shift yield the primary round trips for tensoring with this factor and
its dual. Nondegeneracy gives the required lowest compact type with
multiplicity one on the translation, which together with the round trips
proves irreducibility. `isUnitarizable_translation_of_dominantJacquetDirections`
provides the invariant positive form by proving the weak inequalities on
minimal parabolic coinvariants. Finally
`exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips` realizes the
translation as an irreducible unitary representation with the required
tensoring image and infinitesimal character.
