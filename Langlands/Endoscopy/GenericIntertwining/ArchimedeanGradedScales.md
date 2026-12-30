# Change of additive character on graded classical walls

`RootSpectrum.AtScale` requires every term over every root direction to
have the specified additive-character scale. It places no condition on
the blocks away from the root directions.

Fix a real reductive parabolic pair \(S\), compact labels \(j,k\) and a
path of additive labels with rays in the root arrangement of \(S\) at
the base label, \(j\) and \(k\). Give each path label a positive integral
degree and a wall block. Allow any nonzero real trace scale for each
direction.

`Path.Rays.graded_atScale` propagates `WallBlock.AtScale r` from every
label in the first positive set to every term in every root direction of
the graded spectrum. In a positive direction the starting sign condition
puts every label in the fibre in that first set. The other direction
has the dual list. Dualizing a block preserves its additive character
and hence its scale.

Now take any relative grading on a weight path whose first set lies in
`positiveWeights L` for a standard Levi \(L\). Take a bounded classical
parameter, a nonzero additive character parameter \(a\), and any positive
measure parameter \(m\) for the blocks. `real_atScale` and
`complex_atScale` apply this calculation to the actual block lists.

| Weil group | Twist and component | Scale per real coordinate |
| --- | --- | --- |
| Real | Any fitting twist, `component` | \(\sqrt{|a|}\) |
| Complex | Fitting split twist, trivial component | \(\sqrt{\lVert a\rVert}\) |

For a unitary irreducible Hilbert representation of the zero Levi,
assume `PrincipalWalls` for that spectrum, the given root bases and a
nonnegative base scale \(c\). Theorems `real_wallTests` and
`complex_wallTests` give `WallTests` at scale \(rc\) in the two cases,
using the respective \(r\) in the table. They combine the preceding
termwise calculation with the trace axes of the relative grading and
`PrincipalWalls.wallTests` from `ArchimedeanWallReduced`. The separate
self-dual measure equation used for returning weights is outside this
change of character calculation.
