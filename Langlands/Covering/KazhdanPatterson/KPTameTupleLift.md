# Character transfer for the tame tuple and its cuspidal parameter

`IsKPTameTupleSeries.characterLift` proves the local KP character lift relation
for a tame tuple whose two principal series are irreducible. The hypotheses
include a topological field identification, the Hilbert pairing and diagonal
cocycle conditions, $|n|_F=1$ and $\gcd(n,R(1+2c)-1)=1$ in rank $R$.

For $x^n$ regular semisimple, choose simultaneous singleton classes for the
whole fibre above $x^n$. `KPTupleRootClasses.linearValue` takes the ordinary
relative discriminant sum on the fibre and extends it by zero. Every root is
regular semisimple, so `kpTupleLinearSeries_character` verifies the ordinary
character values. `IsKPTameTupleSeries.inducedStar` verifies the genuine value
at the twisted star image of $x$. The inducing characters are constant on
scalar power fibres by `kpTransportCharacter_eq_of_pow_eq`, so
`KPTupleRootClasses.lift_sum` gives the required numerical identity.
Genuineness and admissibility come from the principal series constructions.

`KPTraceCoverData.tameSeriesTransfer` specializes the result to the finite
place cocycle and the ordered pairs in `IsTameSeriesPair`. The two directions
of continuity are read in the canonical topology of the completion. Finally
`KPTraceCoverData.hasTameLiftParameter_cuspidal` applies the series reduction
at any tame place outside the exceptional set of a spherical cuspidal family,
under the same coprimality and continuity conditions. This gives a spherical
character lift with the specified tuple of Hecke parameters up to permutation.
