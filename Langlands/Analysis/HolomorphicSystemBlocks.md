# Joint generalized eigenspaces of the periods of a logarithmic system

The monodromy step of Appendix A.1 of Casselman and Miličić,
*Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Mathematical Journal 49 (1982), 869–930,
uses commuting period maps on the finite-dimensional solution space.
On a joint generalized eigenspace, a period map splits as a nonzero
scalar times a unipotent operator.

The constructions specialize `HolomorphicPeriodBlocks` to the coordinate
translations of a logarithmic differential system.

`logarithmicSystemJointBlock` intersects the generalized eigenspaces
for one tuple of eigenvalues. The basic period maps commute, so each
preserves the intersection. In finite dimension, the simultaneous
generalized eigenspaces span the solution space by the simultaneous
triangularization theorem, and a solution is a finite sum of vectors
in these spaces. A nonzero joint block has no zero eigenvalue because
each basic period map on the solution space is injective.

On each joint block, the scalar-subtracted period is the restriction
of the nilpotent part of that period on its generalized eigenspace.
Dividing this difference by the eigenvalue gives
`logarithmicSystemBlockNilpotent`. The normalized parts commute since
the restricted operators commute and scalar shifts preserve
commutation. The original period is the eigenvalue times one plus
the normalized nilpotent part.
