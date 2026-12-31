# A positive common coefficient for the finite traces

`KPTraceCoverData.HasPositiveSectorComparison` strengthens
`HasCommonSectorComparison` by requiring its scalar to be a strictly positive
real number inside the complex numbers. For any two distinct auxiliary places
in the selected set, the linear product of traces is a sum of products of
covering traces multiplied by that scalar. The indices are copies of members
of the prescribed family, with natural multiplicities that may be zero.
The embedding of the underlying indices, the models, the multiplicities and
the scalar are independent of the auxiliary pair. The sign condition applies
to the common coefficient. The traces can be complex.

## Derivation

`MatchedPowers.positiveFiniteSum` repeats the single extraction in
`KPFixedCentreCommonFibre` with positive weight hypotheses. It indexes the
compressions by the disjoint union of all the test families. Each power
comparison follows from filling the auxiliary tests, isolating the prescribed
fibre and substituting both weight formulas. The two positive weights are
positive real multiples of each other by `IsKPPositiveWeight.scale`. Hence
`PowerCompressions.extract_positive` gives `PositiveFinitePowerSum`, with a
strictly positive scalar and a single multiplicity function.

`positiveSectorComparison` applies this calculation to a positive tensor
realization from `KPFixedCentrePositiveTensor`. Both weights are positive by
`exists_positiveKPTraceLinearWeight` and `CorrectedPlaces.exists_positiveWeightFormula`.
As in `KPFixedCentreCommonSector`, the spherical fibre provides lifts away from
the selected places. Choose finite local models for all its members, expand
natural multiplicities into copies, and use the isotypic character identity
to compare these models with those from test replacement. This leaves the
same positive coefficient. The theorem assumes matched source powers, the
trace components and the stated complete orthogonal family. It does not
establish an everywhere finite lift.
