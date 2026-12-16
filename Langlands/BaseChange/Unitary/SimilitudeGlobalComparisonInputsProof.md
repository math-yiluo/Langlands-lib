# Global inputs for regular stable base change of unitary similitudes

`similitudeGlobalComparisonInputs` proves `SimilitudeGlobalComparisonInputs`
from `SimilitudeGlobalComparison`. Fix any datum
`D : SimilitudeStableBaseChangeGlobalDatum k M L B n l` under the hypotheses
of that proposition. In particular, both `k` and `L` are totally real. All
four conclusions concern this same `D`.

The proof applies `similitudeStableBaseChangeGlobalTests_of_stabilizingBumps`
to `similitudeStabilizingBumps D` to obtain the global tests. The next two
conclusions are `similitudeAdelicNormFibreCount D` and
`similitudeStableBaseChangeGeometricComparison D`. The proof passes these
three results in order to
`similitudeStableBaseChangeTraceComparison_of_globalInputs D`.

This last implication gives both the positive-centre norm statement and the
trace identity for matched tests under the diagonal Haar comparison. The
coefficient `similitudeTraceComparisonScalar n l` combines the factor
\(1/l\) from the positive scalar norm with the geometric weight ratio
\(1/\gcd(\gcd(2,n),l)\). The conjunction thus supplies the global premise of
`UnramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison` independently
of its local matching and descent hypotheses.
