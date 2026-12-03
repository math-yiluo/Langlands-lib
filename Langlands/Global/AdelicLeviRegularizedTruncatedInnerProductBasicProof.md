# Basic properties of the regularized Levi integral

`leviRegularizedTruncatedInnerProductBasic` proves
`LeviRegularizedTruncatedInnerProductBasicStatement` for every Haar
measure on the Levi and every continuous compactly supported weight.
For arbitrary truncation parameter \(T\), the continuation value is
unique and holomorphic on its coordinate-open locus. If the
continuation has a value somewhere, it agrees with the absolutely
convergent integral on every coordinate-open set of convergence.

The proof applies
`ArthurTruncation.leviTwistedTruncatedInnerProductCommonConvergence_of_rapidDecay`
to `relativeTruncationRapidDecay`. This gives a threshold for \(T\) and
a common open region of absolute convergence for the integrals of
all pairs drawn from two finite families. The reduction
`leviRegularizedTruncatedInnerProductBasic_of_commonConvergence`
uses the meromorphic continuation lemmas for the claims at arbitrary
\(T\). Beyond the threshold it uses the common region to combine the
integrals sesquilinearly. At a parameter where every input pair has a
continuation value, the continuation of the combination has the
corresponding sesquilinear combination of those values.

Lapid defines the twisted integral on the norm-one group in *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, §5.2,
printed p.320. In §7, printed p.324, he uses it on the norm-one Levi and
averages the right translates over \(K\). The theorem treats the weighted
integral on the full adelic Levi defined in
`AdelicLeviRegularizedTruncatedInnerProduct`. For forms with the
\(A_Q\)-central exponents \(x,x'\), the factor \(m^{-(x+\overline{x'})}\)
cancels their central character factors. With compatible Haar measures,
integration in the split direction contributes \(\int\beta\) to the
\(K\)-averaged norm-one integral on the region of absolute convergence.
Weights of integral one recover Lapid's normalization.
