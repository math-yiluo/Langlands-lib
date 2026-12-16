# Unitary descent from a detecting family

`HasFiniteDetection` asks for an auxiliary place, a CM place above it and a
detecting family on the real-base summand. The family must be regular there
and have the division selection test at the prescribed CM place.
`HasFiniteTransferAtPair.detection` chooses the auxiliary prime away from
the one below the division pair. The resulting places of the real subfield
are distinct, so `HasFiniteTransferAtPair.exists_family` supplies the family.
This step assumes twisted trace nonvanishing and uses supercuspidality at
the selected place.

## Spectral construction and origin

`hasUnitaryDescent_of_detection` applies to a stable summand with a unique
closed copy, the two-place datum, the finite and infinite transfers, the
coefficient and its archimedean tests, and the stated rank, signature,
quasi-split and spherical hypotheses. It chooses `SpectralLevels` on both
sides and uses the regrouped division levels and the signature Haar measure
in `nonempty_realBaseFactorization`. The resulting exceptional places are
included in the comparison set along with the auxiliary and selection places.

Compactness of the canonical quotients gives the two trace spectra. The
unitary spectrum uses `signatureInfiniteHaar`, and adelic unimodularity
supplies right invariance for its local measures. The spherical fundamental
lemma and existence of spherical base change give `TraceChartMaps` at the
remaining primes. Enumerating each fibre of places by a finite ordinal and
applying `TraceChartMaps.hasUnitaryDescent_of_spectra` gives one unitary
summand for both the finite and the cohomological conclusions. This argument
is a derived combination of the cited constructions.
