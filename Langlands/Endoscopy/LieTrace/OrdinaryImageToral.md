# Direct images belong to the ambient toral class

Let $K/F$ be a field extension with $K$ algebraically closed. In an ordinary
context $C$ satisfying `CarriesRoots`, take a row $y$ and a rational point
$x$ on the quasi-split ambient side. The theorem `ImageAt.mem_toralTargets`
says that a direct admissible image `C.ImageAt y x` implies
$x\in C.\mathrm{toralTargets}(y)$. The result compares two descriptions of
a point in the ordinary Lie correspondence, derived from `ImageAt` in
`OrdinaryGeometry` and `toralTargets` in `OrdinaryRowCoordinates`.

## The chart calculation

For a regular chart $X$ of a rational Lie element and a conjugating
isomorphism $e$ from the pinned torus to its chart torus over $K$, write $g$
for the conjugator. `RegularChart.geometricPoint_iff` says that $de(v)$ is
the chart's geometric point exactly when $g^{-1}$ carries the rational
vector over $K$ to the pinned toral vector of $v$. To compare the two, map
both sides of the first equality into the ambient Lie algebra over $K$.
This map is injective because the chart inclusion remains a closed immersion
under base change. Functoriality under base change computes the image of the
chart point. `IsConjugatingIso.targetMapLinear_eq` computes the other image
by the adjoint action of $g$.

## Matching coordinates

For changes of torus coordinates $f:T\to T'$ and $e:U\to U'$,
`throughCharts f a e` expresses $a:T\to U$ as $e a f^{-1}:T'\to U'$.
`throughCharts_comp` records the commutative square and
`throughCharts_pullback` gives its effect on characters. These follow
by cancelling inverse isomorphisms.

Write $a$ for the admissible chart isomorphism and $f,e$ for the
conjugating isomorphisms on the endoscopic and ambient sides. Pull the
endoscopic geometric point back along $f$. Transport the resulting vector
by $e^{-1}a_K f$, using `throughCharts` with the inverse changes of
coordinates. By `RegularChart.geometricPoint_map` and the chart
calculation, the two pinned vectors diagonalize $y$ and $x$ respectively.
Admissibility prescribes the action of the composite on cocharacters, so
`ambientCoordinates_apply` identifies the ambient character values.
Finally, a row supplies a diagonalization with regular ambient coordinates.
`orbit_eq_of_mem` and `ambientCoordinates_orbit` carry membership to this
choice of coordinates.
