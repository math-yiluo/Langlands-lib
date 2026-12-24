# The residual temperedness condition at a proper Levi

The degree and Levi conventions come from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.1–1.2, 1.5 and 1.10. This is an internal reduction of the packet
member assertion in [component induction](ComponentSystem.md). It uses the
[proper presentations](ProperInduction.md) that allow arbitrary GL blocks.

## The target and the residual group

`Index.ProperLevi.degree_gt_two` uses the equation
$N=N_0+2\sum k_j$. At component index two, a proper Levi with $N\leq2$
would have residual degree zero and a list of positive sizes with sum one.
The residual group would be split $\mathrm O_0$ and the first size would be
one. The Levi boundary condition excludes this choice.
`ProperInduction.not_abelian_index_two` applies this result at the target
using the component count for positive degree and the hypothesis that an
abelian identity subgroup of index two forces degree at most two.

The residual group can itself be $\mathrm O_2$.
`ProperInduction.PreservesComponent` asks for ordinary temperedness modulo
the full center of the induced representation when every inserted GL block
has Arthur dimension one and the residual class satisfies
`ComponentTempered`. On a torus extended by a group of order two the latter
uses unitarizability. See [the binary criterion](LocalPacketTemperedness.md).
The analytic assertion about induction is a hypothesis.

## Passage to packet members

`LocalGroup.TemperedRepresentation` uses the central quotient with its
Borel Haar measure before splitting. For `tempered_of_summand`, equivariance
and injectivity of the inclusion give the same unitary central character
on the summand. Pull back a smooth functional by the projection and include
the vector. The retraction identity gives equality of the absolute
coefficients on the central quotient, transferring every $L^{2+\varepsilon}$
bound.

`ProperInduction.tempered_factors` reads temperedness of the residual
parameter and the GL block dimensions from the multiset equation and the
two presentation tests. `tempered_members` takes a preimage of each target
occurrence under the given correspondence, then applies the summand
argument to its actual induction. `LocalSystem.proper_tempered` uses
`component_smaller` at the strictly smaller residual index to supply the
residual members. It assumes preservation and the realization of the
correspondence. It needs no multiplicity bound on the summands.
