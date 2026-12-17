# Descent from étale charts of component sheaves

`EtaleFamilyDescentStatement` isolates the passage between the base and
its pointed étale charts in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §5.5, pp. 98–99. In that application families are torsors and
the chart descriptions come from cocharacter quotients.

On a scheme \(X\), fix abelian groups \(A_p\) for all geometric points
\(p\). An assignment on an étale \(U\to X\) gives an element of \(A_p\)
for every lift of \(p\) to \(U\). Let \(R(U)\) be the assignments induced
by families, assumed stable under restriction. The set `locally R U`
consists of assignments induced by families in étale neighbourhoods of
every geometric lift.

`RepresentsFamilies` uses additive isomorphisms from the stalks of a
sheaf to the groups \(A_p\). On every étale test, taking values of
germs through these isomorphisms must be injective with image
`locally R U`.

For an étale chart \(f:Y\to X\), `RepresentsOn` uses the groups
\(A_{f\circ p}\) for geometric points \(p\) of \(Y\). On a test
\(V\to Y\), the required image comes from `locally R` on the composite
\(V\to X\). The function `chartValues` evaluates such assignments by
viewing each geometric lift over \(Y\) as a lift over \(X\).

Assume that every point of \(X\) is in the image of an étale chart
carrying a sheaf with these stalk and section identifications. Then a
sheaf with `RepresentsFamilies` exists on \(X\). For **any** such
global realization and any such chart realization there is a unique
isomorphism from the restricted global sheaf to the chart sheaf that
preserves all values (`RestrictionAgrees`). Restriction here is
`Langlands.Geometry.EtalePullback.restriction`. The sheaves have small
abelian groups of sections even when the prescribed geometric groups
are given in a larger universe.
