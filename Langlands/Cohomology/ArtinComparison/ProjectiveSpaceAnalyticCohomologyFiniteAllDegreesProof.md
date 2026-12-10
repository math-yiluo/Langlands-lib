# Cartan–Serre finiteness on complex projective space

For a coherent holomorphic module on complex projective space,
`projectiveSpaceAnalyticCohomologyFiniteAllDegrees` proves that its ordinary
sheaf cohomology is finite-dimensional over `ℂ` in every degree. It applies
`projectiveSpaceAnalyticCohomologyFiniteAllDegrees_of_cartanB` to
`complexChartCartanTheoremB`, which gives positive-degree acyclicity on the
holomorphically convex chart intersections. The same vanishing in degree one
for the coherent relations sheaf gives surjectivity of the coefficient maps
from finite free modules on these intersections.

The reduction uses the nested-cover argument of Henri Cartan's
*Un théorème de finitude* (Séminaire Henri Cartan, 1953–1954, exposé 17, §3).
Čech refinement between the two acyclic covers is compact on each term
because the closure of each smaller intersection is compact in the
corresponding larger intersection. It induces an isomorphism in cohomology,
so the compact homology argument gives finiteness in every degree.
Smoothness, compactness, Hausdorffness, and coherence of the holomorphic
structure sheaf give the hypotheses on projective space in every dimension.
The theorem `projectiveSpaceAnalyticCohomologyFiniteness` specializes this
proof to degree one.
