# The selected integral in archimedean coordinates

For an adjacent transposition, `kpArchimedeanSelectedLocalIntegral`
identifies the archimedean factor of `kpAdjacentSelectedLocalKernel`
with `kpCoveredLocalIntertwiningIntegrand`. The comparison applies to a
weighted slice whose values agree on the local embedding.

The scalar coordinate uses `ArchimedeanPlaceModel.ringEquiv` followed by
the constant function on the unique inversion root. Its measure is
Lebesgue measure at a real place and twice plane Lebesgue measure at a
complex place as in `kpSelectedInfiniteHaar`. The adelic and local
inversion coordinates both give the elementary upper transvection.
The two transvection lifts project to the same matrix after transporting
the coefficient through the ring equivalence. Every additive parameter
is \(n\) times another parameter, so
`pow_eq_of_map_eq_of_central_kernel` gives equality of the lifts.
