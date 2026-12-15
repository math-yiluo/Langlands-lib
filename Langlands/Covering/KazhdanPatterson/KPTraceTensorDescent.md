# Rational central characters of the tensor tests

`kpTraceRationalCharacter` records continuity and triviality on the
intersection of the centre with the subgroup defining the quotient. With
a central Haar measure and a cutoff for that intersection, its `test`
constructor equips a continuous compactly supported function with the data
of `KPTraceCentralTest`.

`RealizesTensor.rational` verifies these conditions for the two characters
in `RealizesTensor`. On the norm one group `kpTraceLinearCharacter_trivial`
applies since an idele class character is trivial on principal ideles. On
the covering quotient, use `kpTraceSplitCentreEquiv` to lift a central
element to a central element with split coordinate one. If its image is
rational, this lift differs from a rational lift by an element of
`kpSplitCentreLift`. Thus it belongs to `kpAutomorphicSubgroup`. Character
descent and triviality there, from compatibility, give the desired value one.
