# Local lifts of a cone along scalar-extended fibre-product charts

Let \(K\to L\) be an isometric embedding of complete non-Archimedean fields.
For the compatible strong maps \(A\to C\leftarrow B\) over \(K\), assume
`HasAllLocalDomains` for all three atlases. Assume their common space and chart
universe is \(v\) and that the original pair-chart quotient is `Small.{v}`.

Let two compatible strong maps from a test presentation over \(L\) give a
commuting cone into the extensions of this cospan. Assume the test atlas
also has `HasAllLocalDomains`. Suppose the chosen source chart is nonempty
and its images lie in the two retained factor charts of an original good pair.
Equality of the complete cone maps gives the bounded pushout equation.
The extended bounded pushout constructs a homomorphism from the extended
pair algebra to the test algebra.

The image of a test spectrum point gives a point of the extended pair spectrum, and projecting that point gives a nonempty original pair range. Its chosen atlas representative can differ from the initial pair. The bounded restriction between those equal ranges transfers the lift to the chosen chart. Restricting the test atlas to the source chart domain preserves `HasAllLocalDomains`. This gives the domain-closure hypothesis used by `fromChartPullback` to construct the compatible strong map on that domain.

Both complete projections of the lift recover the restricted cone legs. Before scalar extension, composing the change of representative with either projection gives the corresponding original bounded pushout leg. Scalar extension preserves that equality. The extended pushout equations identify the two composites on the greatest source chart, which determines the entire admissible bounded family.

This is the local affinoid pushout step of Berkovich's analytic fibre-product construction, *Étale cohomology for non-Archimedean analytic spaces* (1993), §1.4, printed pp. 29–30 (PDF pp. 26–27), applied to the extended algebras. Literature ID `berkovich-1993-etale-cohomology`, SHA-256 `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
