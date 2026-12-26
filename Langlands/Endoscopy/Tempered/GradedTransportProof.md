# Transporting filtration quotients

`Langlands.Endoscopy.Tempered.gradedTransport` proves
`GradedTransportStatement` using `gradedCompact` and the following observation
about topological groups.

For an open embedding $f:G\to H$ of groups, `compactLeftQuotientComap` pulls
compactness of $Q\backslash H$ back to $P\backslash G$ with $P=f^{-1}(Q)$.
Use inversion to work with $G/P\to H/Q$. The map on cosets is injective by
the definition of the preimage subgroup. Continuity and openness descend
from the composition of $f$ with the quotient map. Its image is also closed.
Indeed, if $aQ$ lies outside it, then the entire open set of cosets
$f(g)aQ$ for $g\in G$ lies outside it, by multiplying on the left by
$f(g)^{-1}$. Thus $G/P$ is homeomorphic to a closed subset of a compact space.

Apply `gradedCompact` in $H$ to the images of the grading subspaces under
$T$. These remain independent and spanning since $T$ is an isomorphism, and
the required orthogonality is given in these coordinates. Taking images
under $T$ commutes with the sums defining the filtration. Consequently,
by the intertwining identity, the preimage of the resulting subgroup is
exactly the subgroup preserving each original filtration step. The observation
above gives compactness of its left quotient.
