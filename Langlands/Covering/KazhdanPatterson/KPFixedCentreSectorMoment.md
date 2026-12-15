# Finite spherical moments of central trace weights

`IsKPSphericalReplacement` records a one-place change of the factor $b$
on an automorphic summand $X$. At a compact open subgroup $J$, require
left invariance of $b$ and replace it by $a*b$ for a Hecke corner element
$a$. The coefficient $c$ is the distribution character of $a$ on an
admissible local representation occurring isotypically in $X$ with
$\dim \rho^J\leq 1$. The local measure, level, test and model are
witnesses in the definition. In particular no division by the original
trace or assumption of a nonzero fixed line enters this condition.

For a fixed family of central summands, suppose the factors are unchanged
outside a finite set $S$ and the replacement condition holds at every
$i\in S$ on every summand $j$, with coefficients $c_{ji}$.
`HasKPSectorWeights.finite` gives new weights
$$
 w'_j=\left(\prod_{i\in S}c_{ji}\right)w_j.
$$
`HasKPSectorWeights.moment` says that if a weight family realizing the
changed factors with the same reference test and measures sums to $A$,
then the displayed products times the original weights sum to $A$.
The summability of the changed family is an input.

The proof first transfers separation by local occurrences to the descended
action, since inserting one coordinate and projecting acts by the given
local embedding. `IsKPSphericalReplacement.change` obtains orbit continuity
from the automorphic action and triviality on the rational part of the
centre from the reference character. It applies `isKPTraceChange_spherical`
to get a one-place law uniform in the remaining factors. Iteration uses
`HasKPTraceValue.finite`, and `HasKPSectorWeights.unique` identifies the
family in the moment formula. The same separation and continuity argument
applied to `HasKPTraceValue.zero_of_no_fixed` proves
`HasKPSectorWeights.zero_of_no_fixed` which says that if the fixed space at a left
invariant factor has dimension zero, the original weight vanishes.
