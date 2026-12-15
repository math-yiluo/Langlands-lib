# Compact open levels for the comparison spectra

`SpectralLevels` specifies a compact open subgroup at each finite place. Every
regular function is integral on these subgroups almost everywhere, and the
components of each adelic point belong to them almost everywhere. `allPlaces`
extends the family by the full group at infinity. `measure` gives each finite
subgroup of the family volume one. Right invariance follows when the adelic
Haar measure is right invariant. For a connected reductive group with compact
canonical quotient, `spectrum` applies `nonempty_traceSpectrum` with these
measures, a chosen infinite Haar measure and any finite exceptional set.

## Construction and origin

For a two-place division datum, use the splitting outside the two indicated
places in `finiteAlgebraIntegralSplitTail`. The compactness, integrality and
eventual membership lemmas for `divisionRealBaseLevel` transport this family
to the smaller field by grouping the places in each fibre.

For the rational unitary group, `exists_unitarySpectralLevels` uses
`unitaryGoodLevels` at every good prime. At the other primes van Dantzig's
theorem gives compact open subgroups. The good primes are cofinite, so the
integrality and membership properties of the good levels suffice. This is a
derived construction for using the same normalizations in the spectral and
local calculations.
