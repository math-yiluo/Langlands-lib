# Degreewise comparison for the global correspondence operator

Let \(X\) be proper over a field \(\Omega\) of prime characteristic
different from \(\ell\). Let \(f\colon Y\to X\) be the finite étale
torsor projection, \(d\colon Y\to X\) a proper second leg, and
\(F\colon X\to X\) a proper endomorphism. The twisted correspondence
has legs \(f\) and \(dF\), written \(d\gg F\) in Lean. Its coefficients
come from a lisse system, a map from the pullback along \(F\) to the
original system, and a map from the pullback along \(d\) to the
pullback along \(f\).

`PackageCohomologyComparisonStatement` says that the cohomology
isomorphism in `ComparisonData` intertwines the scalar extension of
`globalOperator` on the λ-adic side with the corresponding graded map
of `Correspondence.globalOperator` on the pro-étale side.

The proof `packageCohomologyComparison` uses composition and naturality
of proper pullback on compactly supported cohomology to separate
pullback along \(F\) from pullback along \(d\). Naturality of the
composition isomorphism for compact supports moves the mate of the
Galois trace inside the direct image along \(f\). The counit identity
`lowerShriek_map_torsorUpperStarToUpperShriek_comp_counit` then recovers
the Galois trace for the action by inverse deck transformations.
The realized coefficient map between the two pullbacks contributes an
inverse pullback comparison at \(f\). The trace compatibility square
includes that inverse, so the endomorphism, proper pullback, and trace
squares in `ComparisonData` paste to give the asserted intertwining.
