# From regular word comparisons to discrete square comparisons

`kpArchRegularPacket` proves `KPArchRegularPacketStatement`. It uses the aggregate density hypothesis only on the chosen covering fibre, separately for each real label and finite test.

Apply `kpOrdinaryDiscreteExpansion` to the given decomposition. Use the subtype of ordinary spherical indices with the prescribed outside traces and determinants. For a regular pair, `kpSignedPacketMoment` and `KPDiscreteHeckeMoment.hasSum` isolate this subtype and the covering fibre. Splitting the signed sum identifies the sum of the covering weights with the total ordinary compression trace on the subtype.

For a projected correlation $B(t)$, apply `kpArchRegularInterpolation` to the aggregate density and any finite list of covering characters. It produces a regular pair preserving all those evaluations. Uniqueness of the sum identifies the ordinary total for this pair with the integral of $B(t)$ against the aggregate density, which by hypothesis is the sum of the weights at $B(t)$.

First use the empty list of characters, the nonnegative integral finite test and the distinguished label. Positivity of square traces from `KPManifoldTraceFactor.positive` gives a test with strictly positive real total. The ordinary subtype is therefore nonempty. By `kpOrdinaryPacketMultiplicity`, its total equals the trace on the chosen member for every operator. Equality of the two outside invariants gives equality of the Euler polynomials and hence the indicated eigenvalues and isobaric parameters.

Given the factorization of this summand on regular pairs, repeat interpolation with its proposed covering character as a singleton list. This gives a convergent identity for all projected squares. On the isolated system the signed sum is zero. The scalar algebras with their identity characters and no auxiliary terms therefore witness every required moment, since each word contributes just a common scalar. The one-term argument in `KPOrdinaryPacketDetectionProof` applies `kpDiscreteManifoldMomentReduction` to give the square comparison.
