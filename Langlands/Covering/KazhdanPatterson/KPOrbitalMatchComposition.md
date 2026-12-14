# Compatible measures for normalized orbital matches

`KPOrbitalMatchAt.OnCompatible` requires equality of the two orbital distributions
on the given tests, each multiplied by the square root of the modulus of its
adjoint discriminant. It quantifies over all compatible quotient measures for
which the integrals converge and the given stabilizer isomorphism preserves the
two-sided stabilizer Haar measures.

`KPOrbitalMatchAt.apply` derives this formula from `KPOrbitalMatchAt` when the
source unit group is locally compact and the source algebra Hausdorff. The two
Borel structures on the source quotient coincide. Mapping back by the inverse
stabilizer isomorphism identifies the two source stabilizer measures. Then
`IsCompatible.unique` identifies the quotient measures.

Conversely, `of_compatible` constructs the required measures in characteristic
zero for a regular source point in a semisimple algebra with its module topology
and a source group Haar measure. Transport the target stabilizer Haar measure
back along the isomorphism. Unimodularity gives a two-sided group Haar measure,
so `compatibleMeasureExists` produces a source quotient measure. Its regularity
allows `regularOrbitalConvergence` to supply convergence. `iff_onCompatible`
combines the two implications under their joint hypotheses.

`trans` composes matches by using the measures supplied by the first match as
inputs to the second. `symm` applies `of_compatible` to the reverse direction
and `apply` to the forward direction, using regularity at the new source and
transporting measures by the inverse stabilizer isomorphism.
