# From a placed torus to a chart on the given subgroup

Let $C$ be a chart, $j:H\to G$ a subgroup inclusion satisfying
`Chart.Subsystem` for $S$, and $K$ the separable closure of the local
field. `Chart.Placement` records a Galois pinning on $H$, a geometric point
$g$ of $H$, and an isomorphism $e$ from the ambient pinned torus to the
subgroup pinned torus over $K$. The isomorphism followed by the subgroup
torus inclusion, conjugation by $g$, and the base change of $j$ must give
`C.torusIncl`. This is a condition on morphisms of group schemes.

Given this placement, `Placement.chart` constructs a chart on $H$ with
precisely that pinning and conjugator. `Placement.restricts` proves
`Chart.Restricts` for $j$ itself. The construction is independent of the
choice of transport. Existence of the placement is a separate question.

## Construction

Write $c$ for the ambient conjugator. In the pinned coordinates the
embedding is $J=\operatorname{Int}(c)^{-1}\circ j_K\circ\operatorname{Int}(g)$.
The torus square for $J$ follows by canceling conjugation by $c$. The
linear equivalence `move` applies the differential of conjugation and
then identifies the Lie algebra of the base change with the geometric Lie
algebra. This agrees with applying the adjoint action after base change.
Functoriality and cancellation identify the differential of $J$ with
that of $j$ through the two equivalences.

By `Chart.Subsystem.root_mem_iff` the ambient raw root vectors in the
image of $dJ$ are exactly those indexed by $S$. Hence
`LeviCoordinates.ofRootImage` supplies the integral coordinates for $H$.
Choose preimages of those raw root vectors. They are nonzero, and
monicity of $J$ reflects the weight space condition after pulling back
the acting torus by $e^{-1}$.

Use the linear expansion from `FacetSubsystemExpansion`. For the toral
identity, push a tangent of the ambient pinned torus through $e$. Its
character evaluations give the required coordinates by cancellation of
$e$ and $e^{-1}$. The differential of the torus square then gives the
toral expansion by injectivity of $dj$. For the root identity, the
expansion of a single coordinate vector maps to the corresponding
ambient root vector, as does its chosen preimage after `move`. Linearity
and the finite sum of single-coordinate vectors give the full formula.
Finally the original square on geometric points gives the torus clause
of `Chart.Restricts`, with characters preserved. The formula for the
inherited expansion gives its Lie algebra clause.
