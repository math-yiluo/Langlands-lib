# Exceptional primes for the two comparison spectra

`IsComparisonSet` requires a finite set of rational primes to contain the
finite part of `divisionBadPlaces`, one auxiliary prime and the primes below
two prescribed CM places and a finite set of places of the real subfield.
It also requires compatibility of the chosen division levels with the rational
good levels outside this set. `IsComparisonSet.good` shows that every remaining
prime is good by the definition of `divisionBadPlaces`.

## Origin and construction

The derived lemma `exists_comparisonSet` starts with the finite set given by
`exists_compatibleDivisionLevels`, whose compatibility persists under enlargement.
Taking the union with the specified exceptions gives all the required inclusions.
The lemma `comparison_preimage_iff` uses `finitePlacesAboveTower` to identify
restriction to the rational field with restriction through the intermediate
field. Thus the exceptional CM places are precisely the places over the
exceptional places of the intermediate field.
