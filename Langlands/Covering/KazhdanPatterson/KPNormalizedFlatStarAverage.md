# Continuation of Weyl transport for star averages

`KPNormalizedFlatStarAverageStatement` compares a holomorphic continuation of the
normalized intertwining integral of a star average with the star average of
`kpNormalizedFlatSection` for the conjugate subgroup and character. The latter is
twisted by the Borel height at the Weyl-transformed parameter. The comparison
holds throughout the source strip when the untwisted normalized values lie in
the conjugate Eisenstein section space and the target star quotient is compact.
The statement uses the factorizable-sections properties and the probability
Haar measures on the two star quotients.

`IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_weyl` derives this
comparison from `kpSectionAverageNormalizedIntertwining` on the dominant
chamber. For a normalized family with reciprocal root-power Hecke characters
and their completed \(L\)-functions, the degree-zero compact derivative
coordinate gives joint continuity of the untwisted normalized value on compact
parameter sets times compact subsets of the cover. The cover has compact
neighborhoods because its projection is a local homeomorphism. The weighted
integrand descends along the open quotient map by star covariance. It is
holomorphic in the parameter at each quotient point, and joint continuity and
compactness give a uniform bound on each compact parameter set. The parametric
integral theorem gives holomorphy of the conjugate average.

On the regular part of the dominant chamber, the defining normalization
identifies each untwisted value with the height-untwisted standard integral
times its scalar normalization factor. Linearity of the star average and the
convergent transport identity give the equality after restoring the height.
The regular dominant locus contains an open neighborhood, so the identity
theorem on the convex source strip gives the claimed equality.
