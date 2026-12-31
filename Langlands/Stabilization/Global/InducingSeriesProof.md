# Finite restrictions of an inducing series

`inducingSeries` proves `InducingSeriesStatement`. Fix a finite set $S$ of
basis indices. Take the image of $S\times\Omega$ under the block coordinate
of `row`. In each such block, retain exactly the lifts witnessed by pairs
in this product. The witnesses give essentiality and the required
separation modulo conjugacy and the centre. To assign an orbit to a lift,
choose any witness and project it to $S$. Applying `distinct` with the
central element $1$ proves that a lift from $(i,\omega)$ is assigned $i$,
even when another translate gives the same lift.

Keep **every** standard label of each retained block. For the simple
modules take the union of all their finite composition supports. Each head
belongs to this union by its diagonal multiplicity one. The embedding of
heads, the strict weight inequalities and the disjointness of simple
cores therefore restrict to the resulting finite sets.

For each standard label, extend its trace sum to that union by zero.
`Finset.sum_subset` uses vanishing of the multiplicity off its support,
and `Finset.sum_subtype` expresses the result as a sum over the finite
constituent type. The block extensions, dual characters, outer action and
test space are unchanged, so the symmetry and transport formulas restrict
directly. This gives the required `StandardTraces` and `Blocks` for $S$.
