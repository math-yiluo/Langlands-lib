# Descent through the global identity extension

The invariant descent formula of Arthur, *A stable trace formula II.
Global descent formulas*, §2, p. 25, (2.8), involves a central quotient
and an orbit of unipotent distributions under lifted components.
This file derives the local construction when the quotient map is the
identity and a global component represents the full centralizer.

`TrivialQuotient.extension` uses the identity on every group and simply
connected cover, comparing a frame with itself. The rank-zero torus is
the kernel. `globalExtension` uses these maps at each place as well,
so the compatibility squares commute by the identity laws.

Suppose $x$ belongs to component $i$ of $G$ over a number field and
$f:H_j\to G_i$ represents the full centralizer of $x$. Since $H_j$ is
connected reductive, the full centralizer agrees with its neutral
component. `represents_descendant` proves the global range condition.
For a finite set $S$, `localDescendant` assembles the localized maps of
$f$ and uses `ComponentLocalization.represents_descendant` to check the
range on all local test schemes. `inclusion_rationalAt` identifies the
image of the tuple of a rational point with the tuple of its image by
naturality of scalar extension.

`connected_at` gives connectedness at every place of $S$. Given a basis
and `ConjugationCompatible` for the localized tests and the invariant
unipotent distributions on the chosen component, `orbitSum` applies
`LocalDescendant.invariantOrbitSum_of_connected`. It evaluates the inner
sum of any coefficient function at the single starting index. This leaves
the summation over global lifts untouched.
