# The initial topology of the cover Schwartz space

`coverSchwartzDerivativeCLM` expresses each weighted mixed derivative
coordinate of `CoverSchwartzSpace` as a continuous complex-linear map
into \(L^1\). These maps use the topology already defined by
`CoverSchwartzSpace`. The measure is the one defining that space.

The empty derivative word is the orbit function. Induction on the word
and uniqueness of the one-parameter derivative identify each coordinate
with the weighted restriction of any compatible family of derivatives.
Taking sums and scalar multiples of these families proves linearity,
which passes to \(L^1\). The initial topology gives continuity of the
coordinates and the criterion `continuous_into_coverSchwartzSpace_iff`.
Applying the criterion to addition, negation, and scalar multiplication
makes the Schwartz space a topological complex vector space.

This is the initial-topology calculation for the weighted \(L^1\) orbit
derivatives in `CoverSchwartzSpace`. It allows the compactly supported
Schwartz tests in the Cayley–Hamilton construction to be combined
continuously in the parameter.
