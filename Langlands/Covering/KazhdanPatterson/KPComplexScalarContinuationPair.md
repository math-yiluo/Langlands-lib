# The pair of complex scalar continuations

`kpComplexScalarContinuationPair` applies to a scalar flat family of
complex principal-series functions with a compact-finite value. The
forward value satisfies the holomorphic selected-coordinate comparison
with shifted reciprocal complex Gamma factors. For parameters in both
strips and a common open dense locus, the reflected flat family through
that value has a reverse continuation. At the reflected parameter it
returns the input times the square of the covering degree.

The proof uses `kpComplexSimpleNormalization` to choose holomorphic
values at every local argument on each side. The ordinary integrands are
continuous and integrable in the strict right half-plane by
`integrable_kpComplexIntertwiningIntegrand`. The Gamma identity supplies
the cleared comparison in `IsKPSelectedLocalContinuation`.
`kpComplexAdjacentScalarInverse` gives the common locus, compact finiteness
of the forward value, and the inverse scale.
