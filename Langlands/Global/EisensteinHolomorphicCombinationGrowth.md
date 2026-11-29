# Compact holomorphic combinations in a uniform-growth space

`CompactHolomorphicCombinationGrowthStatement` concerns finitely many
continued sections with local meromorphic presentations in fixed-level
uniform-growth spaces. Let `O` be an open set on which the coefficient
functions and every scalar evaluation of the combined family are
holomorphic. Assume the pointwise combination agrees with the prescribed
family on the intersection of `O` with a dense set. On each compact
`C ⊆ O`, the proposition gives a continuous map from `C` into one
`UniformGrowthFrechetSpace` whose underlying functions are the prescribed
family. The space has one growth exponent and one open finite level. Its
image of `C` is compact.

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*
(2024), §3.1, p. 192, gives the local numerator and denominator definition
of meromorphy. The Corollary in §8.6, p. 226, gives the Fréchet-valued
meromorphic continuation that motivates these premises. The conclusion
here is derived from those local presentations and includes parameters
where individual summands have poles.

`exists_localGrowthLift_of_holomorphicCombination` uses
`exists_common_normalization_of_meromorphic` at a parameter in `O`.
This gives one scalar denominator and a weakly holomorphic numerator
linear in the constant coefficient vector. Evaluating that numerator on
holomorphic coefficients gives a weakly holomorphic numerator, as each
scalar test becomes a finite sum of products of holomorphic functions.
The identity with the denominator times the prescribed family holds on
a dense set near the parameter. Continuity of each scalar evaluation
extends the identity throughout the intersection with `O`. The denominator
has a nonzero germ there at the parameter. The Fréchet-space removable
singularity theorem yields a weakly holomorphic lift, which is continuous
by `UniformGrowthFrechetSpace.continuousOn_of_differentiableOn_dual`.

`exists_compactGrowthLift_of_local` takes a finite subcover of `C` by
such neighborhoods. It uses an upper bound for their growth exponents
and the intersection of their open levels. The continuous inclusions
into the resulting space preserve evaluations at every adelic point.
On overlaps the lifts therefore agree by injectivity of the evaluation
map. The induced map on `C` is continuous because it agrees near each
point with one of the continuous lifts. `compactHolomorphicCombinationGrowth`
combines these two steps.

[Journal article](https://doi.org/10.1090/jams/1020)
