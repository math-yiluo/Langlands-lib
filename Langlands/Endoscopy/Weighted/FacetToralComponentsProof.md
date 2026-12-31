# Separating a transported split bound

`facetToralComponents` proves `FacetToralComponentsStatement` from
`FacetToralDetectionInputs`. Write $H_d(Y)$ for the split bound at $v$ and
depth $d$ on $\operatorname{Ad}(z)Y$. The hypothesis on $z$ says that
$H_0$ holds on the toral vectors whose values on all characters are integral.
Under the stated good-prime, rank and chart normalization hypotheses, the
proof shows that $H_d$ can be tested on the toral part and each root part
separately.

First we compute the toral restriction of $H_d$. The theorem `orbitDepth`
shows that if the conjugated toral vector has depth at least $d$, then
all character values of the original toral vector have valuation at least
$d$. For the converse, `map_toral_bound` takes an integral basis $b_j$ of
the character lattice and the dual coordinate maps $\delta_j$ with values
in the separable closure. Each $\delta_j$ is integral on every character,
so its toral vector satisfies $H_0$. In the expansion
\[
(T,0)=\sum_j T(b_j)\,(\delta_j,0),
\]
each coefficient has valuation at least $d$. Linearity of `expand` and
of the adjoint map, followed by the scalar and sum rules for `splitBound`,
gives the asserted depth for the entire toral vector.

The filtration $H$ is now `SubsystemMotion.Compatible`. Addition and
integral scaling follow by linearity, and the bracket condition follows
from `Lie.adjoint_lie` and `splitBound_lie`. In particular,
`Compatible.root_projection` isolates each root component of a vector
satisfying $H_d$. Subtracting the sum of those components leaves the toral
part by `decompose`, so the toral restriction just proved gives the desired
character inequalities. Conversely, `Compatible.root_sum` and addition
reassemble the vector from the bounded components. Linearity moves the
root coefficients outside the adjoint map in both directions.
