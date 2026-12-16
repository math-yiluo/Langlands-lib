# Stable unitary descent at a supercuspidal division place

`clozelUnitaryDescentSupercuspidal` proves
`ClozelUnitaryDescentSupercuspidalStatement D C`. The supercuspidality
assumption concerns `P.localComponent w` alone. The proof obtains a closed
irreducible summand `T₀` of the canonical unitary quotient that satisfies
both unramified base change and the cohomological conclusion.

## From the given transfer to test functions

Use `D.divisionRingOfIsDivision` to work with the division ring structure on
`A`. In `descentOfDivisionRing`, the finite transfer witnesses and an infinite
splitting chart give the two-place division datum. Transfer at `w` gives the
supercuspidal presentation used in `isUniqueClosedCopy_of_supercuspidal`.
Uniqueness of the closed copy and stability of `T` allow the canonical twist
to be used on this summand.

`HasFiniteTransferAtPair.detection` constructs matching finite tests. At the
division pair the first factor selects the prescribed representation. A split
auxiliary place above a different rational prime supplies regular support.
The nonsplit places are quasi-split by the hypothesis away from `v₀`, since
`v₀` itself splits. Here `harrisClozelTwistedTraceNonvanishing` supplies the local
nonvanishing.
At infinity `exists_regularCoefficient` chooses one coefficient system for the
regular weight. `harrisClozelRealPlaceInputs` gives the corresponding signature tests
via `exists_harrisClozelArchimedeanTests`, with Haar measures chosen separately
at the distinguished and compact factors.

## Good finite places

Fix the division datum `D`. The proof constructs `HasSphericalTestMatching D`
by applying `isMatchingAt_spherical_of_regular` with
`unitaryRegularSphericalFundamentalLemma`. This compares each spherical test
with its transfer for every unramified chart and every base change on that
chart, with the two levels of volume one. `IsMatchingAt` only tests regular
norms. The restriction to regular norms leaves the **whole spherical algebra**
available for variation.

`unitarySphericalBaseChangeExistence` gives the base changes used by the maps
on trace charts. `isMatchingAt_tuple_of_matching` applies spherical matching
to the product of independently varying Hecke functions over the completions.
The resulting comparison and the character separation and base change
properties of the tuple maps enter `nonempty_primeCornerMaps_of_matching`.

## Comparison and selection

`hasUnitaryDescent_of_detection_of_matching` chooses compatible levels and a factorization
over the real subfield. It includes the exceptional places of the factorization,
the selection place and the auxiliary place in the comparison set. It constructs
the two trace spectra and the spherical transfer maps away from that set.
`TraceChartMaps.hasUnitaryDescent_of_spectra` then applies the stable trace
comparison to the matching tests with varying good Hecke factors. For each
extension of the comparison set, the scalar relating the twisted division trace
to the unitary trace is nonzero and common to the variations there.

The finite and infinite detection results give a nonzero twisted coefficient
for `T`. The selection test forces supercuspidal support, so rigidity and
multiplicity one isolate this term by its good Hecke characters.
`TraceChartMaps.exists_finiteDescent` obtains a unitary term with matching
characters and nonzero coefficient. On the fixed lines the matching scalars
and split transfers give `IsUnramifiedBaseChange`. The comparison works for
all trace charts. `TraceSpectrum.hasFiniteDescent` passes to charts compatible
with each `Kf`, allowing the finite exceptional set to depend on `Kf`.

## Cohomology on the same summand

Comparison also gives trace class. The nonzero coefficient on the selected
unitary term gives nonzero infinite trace, so
`exists_cohomology_of_signatureCoefficient` gives an embedded irreducible
Harish-Chandra module with nonzero relative cohomology. Uniqueness of the
highest weight and transport between coefficient systems in
`hasCohomologicalDescent_of_one` give the assertion for every admissible choice
of infinitesimal character, weight and coefficient system on this `T₀`.

## Origin

The argument follows the trace comparison and spectral descent in L. Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4, especially Lemma 4.6
(p. 126) and Proposition 4.11 (pp. 129–130). The selection and isolation steps
use the additional supercuspidality in the stated variant.
