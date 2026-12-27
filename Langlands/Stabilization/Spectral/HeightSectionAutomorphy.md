# Automorphy at a prescribed parabolic height

Let $P=MU$ be a standard parabolic of a connected reductive group
over a number field. Fix a maximal compact $K$ giving Iwasawa
decompositions for $P$ and the minimal standard parabolic. Assume
its inverse images in all the standard Levis are maximal compact.
Use the archimedean part of $K$ and a closed matrix embedding for
the automorphy conditions.

`HeightSectionAutomorphyStatement` concerns an automorphic function
$\psi$ on $U(\mathbb A)M(F)\backslash G(\mathbb A)$. For a prescribed
height $b$, let $a(g)$ be the positive split point whose logarithm
is $b-H_P(g)$. Then
$$
  g\longmapsto \delta_P(a(g))^{-1/2}\,\psi(a(g)g)
$$
is automorphic on the same quotient. This is the `heightSection`
of `InducedHeightSection`. The translating point varies with $g$.

This result derives from the parabolic slice criterion
`ParabolicSliceAutomorphyCriterionStatement` and constant extension
from the norm-one subgroup of $M$. It applies in particular to
automorphic constant terms along the minimal parabolic in the study
of the residual spectrum. It asserts no square integrability away
from that specialization.
