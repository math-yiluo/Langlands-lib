# The real-place pair at signature `(n−1,1)`

`Langlands.RealReductive.Bridge.clozelNoncompactPairReduction` proves `ClozelNoncompactPairReductionStatement`. It uses the common complex test at `p = n−1` and the Euler–Poincaré function for the given coefficient. The unitary test is `f = a fEP` with `a = (−1)^(n−1)/n`. This same nonzero scalar multiplies the Euler characteristic for every irreducible unitary representation.

The single matrix factor turns the Harris differential into the differential in the shared test. Apply that test with the given weight and complex Haar measure to obtain `φ`. Identify the compact group and complex Lie algebra by `clozelNoncompactPair`. The exponential tangents and `clozelNoncompactCoefficient` give a finite-dimensional Hilbert realization with the original trace and differential. Push the given unitary Haar measure to the zero group. Connectedness and the equality of the zero group with the whole group permit the orbital premise with the whole group as support neighbourhood.

The signature factor has exponent `(n−1)(n−(n−1)) = n−1` and denominator `choose n (n−1) = n`. For `n = 1`, the factor is `1`, the signature is `(0,1)` and the comparison of Euler sums has tangent dimension zero. `clozelMatrixTest` gives the scaled function's matrix test property and bi-finiteness under the identified compact subgroup.

For each representation, `clozelNoncompactRepresentation` gives admissibility and finite length. Apply the trace clause and use `clozelNoncompactMeasures` and `clozelNoncompactCohomology` to recover the original trace and Euler sum. `clozelTraceScaling` scales this trace while leaving the identity intertwiner unchanged.

For each regular orbit, `clozelNoncompactRegularity` distinguishes the two orbital clauses. Transport the given orbital data using `clozelNoncompactMeasures`. The nonelliptic integral vanishes. In the elliptic case equality of centralizer masses and equality of coefficient traces give the required weighted integral. The shared test applied to these identities gives association with the scaled function and the elliptic twisted orbital conditions for `φ` together.

The real-place application is Clozel (1991), §3.4, printed p. 118, (3.19) and Corollary 3.11, and (4.15), printed pp. 125–126. The binomial normalization is also seen for trivial coefficients in Clozel–Labesse (1999), Appendix A, Théorème A.1.1 and Corollaire A.1.2, printed pp. 120–123. Here the factor is taken directly from `ClozelComplexTestStatement`.
