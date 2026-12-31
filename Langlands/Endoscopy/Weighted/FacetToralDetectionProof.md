# Detecting an apartment from the integral toral lattice

`facetToralDetection` proves `FacetToralDetectionStatement`. For a normalized
chart with the stated rank and residue characteristic bounds, pull back the
filtration at $v$ by $\operatorname{Ad}(z)$. If the pullback at depth zero
contains all integral toral vectors, one rational position $w$ describes the
pullback at every rational depth.

The proof supplies three results to `facetToralDetectionReduction`.
`facetToralComponents` splits the pullback condition into the usual toral
bound and separate tests on the root lines. The reduction assigns a rational
depth $q_a$ to each such line by `ToralDetection.line_depth`. Then
`facetRootDepthRelations` gives $q_a+q_{-a}\leq 0$ and
$q_a+q_b\leq q_{a+b}$ whenever the sum is a root.
`facetRootDepthSum` gives $\sum_a q_a\geq 0$ by the adjoint determinant.
The reduction applies `SubsystemMotion.exists_toral_of_root_inequalities`
to realize the depths as root evaluations at $w$. Substitution in the
component tests gives the required equivalence of bounds.
