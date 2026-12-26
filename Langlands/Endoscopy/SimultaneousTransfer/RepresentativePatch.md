# Enumerating nearby rational representatives

This is a sufficient criterion for the finite reindexing used in
the [regular matching argument](RegularForward.md) for the sums of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4 (pp. 34–35). Compactness and separation concern a choice
of representatives of rational classes and must be checked on the
particular family under consideration.

## A finite family over a parameter

Let \(S(t)\) be finite subsets of a space \(P\), with \(t\) in a
Hausdorff space \(T\). A `RepresentativePatch` at \(a\) supplies a
compact subset of \(T\times P\) whose fiber over every sufficiently
nearby \(t\) is exactly \(S(t)\). Each \(j\in S(a)\) must have an open
neighborhood \(V_j\) in \(P\) meeting each sufficiently nearby \(S(t)\)
in at most one point.

`nearby` works for any open neighborhoods of the central representatives.
Cut the compact graph by the closed condition that its second coordinate
lies outside their union. Its projection is compact and hence closed in
\(T\), and misses \(a\). Outside this projection, wherever the graph
agrees with the prescribed fibers, all representatives lie in the union.
In particular an empty central fiber remains empty locally.

Now take \(P\) Hausdorff and a continuous track \(x_j\) through each
central representative with \(x_j(t)\in S(t)\) near \(a\).
For `enumerate`, the equality locus of two tracks is closed. Distinct
central tracks therefore remain distinct after finitely many neighborhood
restrictions. Each track stays in its own \(V_j\) locally. The preceding
projection argument puts every nearby representative in some \(V_j\),
where separation forces it to equal \(x_j(t)\). These tracks give the
required bijection, with no prior assumption on nearby cardinalities.

## Application to the source of transfer

`Source.FullTrack.continuous_points` restricts the continuous family of
orbit maps from the properness hypothesis to the identity coset and
projects to the second coordinate. This yields continuity of the track
in the space of regular source points.

`LocalMatching.branchOfPatch` applies `enumerate` to the chosen rational
representatives of each auxiliary row on a locally compact Hausdorff
parameter space. Besides the compact graph and separation it requires
one full orbit track through each central representative, membership in
the nearby representative sets, continuity of the target at the center,
and [variation data](FactorVariation.md) on matching pairs agreeing with
the tracks near the center. `branchOfVariation` then supplies a regular
branch with locally constant factors and full quotient orbital integrals.
