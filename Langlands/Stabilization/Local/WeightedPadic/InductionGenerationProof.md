# Simultaneous generation of tempered traces

`inductionGeneration` combines six inputs using `Generation.reduction`.
`Generation.finiteCharts` reduces to finitely many charts whose inducing
Levis contain a common maximal split torus. On each chart,
`Generation.primitiveFiniteness` lets us choose representatives of primitive
pairs up to twist with only finitely many classes visible at each Levi level.
`Generation.temperedInduction` realizes the resulting
series on the prescribed compact pictures, so the comparison of fixed
vectors in the reduction gives finite support at each ambient level,
uniformly in the imaginary parameter.

`Generation.inStages` lets the reduction descend in the dimension of the
inducing Levi until it reaches a primitive pair. The comparison with the
chosen family keeps the translation, dual lattice map and scalar phase
throughout the descent. This gives the span assertion for entire inducing
families. For the pointwise assertion, `Generation.irreducibleSpan` reduces
a tempered trace to irreducible twisted traces. Each occurs at parameter
zero by `Generation.identityInduction`, so evaluation of the family
expansion suffices.
