# A cuspidal auxiliary map for one weighted difference

James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 34–39, derives the local maps in the quasi-split case by germ
cancellation, compact modification and descent. This module proves a
conditional version for the difference `individualDifference C i` of
`LocalIndividualGerms`, in the case with no principal intermediate row.
Its convention is invariant evaluation on the transferred argument minus
the individual endoscopic integral. In particular the ambient weights
are those of `AmbientTransfers.individual`. Application to (3.2′)
requires identifying this convention with the desired stable weighted
row for the localized datum.

`IndividualGermAt` collects the finite expansion at one semisimple
parameter and the hypotheses on its top term. The noncentral alternative
requires the descent zeros. The central alternative requires elliptic
zeros and annihilation of the remaining rows by the chosen tests.
`expansion_of_individual` applies `IndividualExpansion.regular` at every
parameter. The intermediate terms disappear by comparison at larger
Levis. The remaining term is the ordinary stable Shalika projection.
`germsOn_of_individual` gives the `GermsOn` hypothesis on the set of
auxiliary Levi points regular in the auxiliary ambient group.

Alternatively `MatchingGermAt` collects the hypotheses of
`MatchingLevi.exists_individual_germ` from `LocalMatchingGerms`.
These include the existence of a source centre at the norm of each
parameter, the paired source expansions of (3.3) and the alternatives
for the top term used to derive (3.4). Under the earlier source germ
identities, `germsOn_of_matching` obtains `GermsOn` on the smaller set
of common strong matching rows. This set separates stable orbital
classes by `MatchingLevi.dense` and `separates_of_dense`.

`IndividualDescent` specifies one Levi restriction, its continuous
parameter map, the transfer at that Levi and the comparison diagram for
induction. It requires compatibility of the two routes on common regular
points and both source descent formulas on the transferred distributions.
The proof of `vanish` applies `InducedDiagram.induced_individual`, which
uses only earlier comparisons for nonzero descent coefficients.
`individualTarget` intersects the image of tests satisfying the full
central law with the common kernel of these constant terms on each
height slice. For cuspidality with respect to all proper Levis the
family of diagrams must cover all of them.

For `exists_individual_epsilon` one supplies a separating set of regular
rows, `GermsOn` for the submodule of tests, and the height, compactness
and smoothness data of `FullCentre.exists_epsilon`. Both constructions of
`GermsOn` above use finite dimensionality of the local test quotients
at the auxiliary parameters. The compact modification must be admissible
on that submodule. Its regular row must agree with the indicated
difference, and the supplementary row must satisfy the bound on a height
section. Both rows transform by the inverse central character on a
translation-invariant separating set. Subtracting their transformation
laws gives the same law for the correction. In `FullCentre.theta_mem`,
separation extends this from the common regular set, and
`FullCentre.mem_orbital_iff` gives a full central representative.

`FullCentre.exists_epsilon` now produces the compact map \(e\) and
the almost compact map \(\epsilon=e-\theta_M\). The former realizes
the supplementary values, and the latter realizes the given difference
at every point of the separating set and on every stable geometric distribution.
In the geometric identity only finitely many slices contribute.
`mem_individualTarget` uses this identity on induced distributions, which
are geometric by `RestrictionParameters.geometric`. The preceding descent
argument and `mem_cuspidal_iff_induced` allow the codomain of \(\epsilon\)
to be restricted to `individualTarget`. Neither vanishing on induced
arguments nor comparison at the current Levi is among the hypotheses.

The full character part of `individualTarget` uses `H.HeightComparison D`.
Thus compactness on each projected slice can be tested using finitely
many full heights up to translation by the auxiliary kernel.
