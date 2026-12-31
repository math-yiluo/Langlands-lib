# Tame representatives of split filtrations

`FacetTameOrbitTranslateStatement` isolates the geometric part of
`FacetTameOrbitLatticeStatement` in `FacetToralDescentKP`. Assume the
Waldspurger characteristic and rank bounds and a chart normalized by words
and realizing a transport. Pull back the split filtration at a rational
apartment point $v$ along the adjoint action of any geometric group point
$a$. If the resulting filtration has a `Chart.HasTamePresentation` as in
`FacetToralApartment`, the statement asserts that it is also the pullback
at some rational point $w$ by a group point $g$ fixed by the subgroup
fixing the tame field. One pair $(g,w)$ must work at every rational depth.
There is no restriction on the denominators of $v$ or $w$.

This internal statement comes from separating two operations in descent.
First one seeks a tame representative by using a regular integral toral
vector, positive root coordinates and the finite inequalities of the
presentation. Moving a torus factor into the apartment coordinate explains
the freedom to change the point. Then one can ask for a building point over
a finite tame field and use Galois stability of the filtration to study
fixedness. The statement concerns only the first operation, so it imposes
no Galois stability hypothesis on the filtration. This module states the
claim without proving it.
