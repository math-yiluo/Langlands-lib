# The topology of the actual similitude scheme points

Let \(A\) be an \(R\)-algebra with a finite basis \(b\) and an involution
\(\sigma\), and let \(S\) be a commutative topological \(R\)-algebra.
`affinePointsHomeomorph` upgrades the multiplicative equivalence
`affinePointsEquiv b σ` between the \(S\)-points of the similitude group
scheme `groupScheme b σ` and the similitudes `σ.Points S` of
\(S\otimes_R A\) to a homeomorphism. On the scheme points the topology is
the global-function evaluation topology
`GroupScheme.affinePointsTopologicalSpace`. On the similitudes it is the
subspace topology from the units of \(S\otimes_R A\), with its module
topology over \(S\), and the units of \(S\).
`affinePointsHomeomorph_apply` records that the underlying map is
`affinePointsEquiv b σ`.

The coordinate ring `σ.similitudeCoordinateRing b` has variables for the
basis coordinates of an algebra unit and of its inverse, the multiplier
and the inverse multiplier. Evaluating these variables at a scheme point
recovers the corresponding coordinates of its similitude. Evaluation of a
global function is continuous on scheme points. Hence the forward map is
continuous into the units topologies. Every global function is the class
of a polynomial in the same variables, so its evaluation on a similitude
is a polynomial in continuous coordinates. This gives continuity of the
inverse map. The argument uses only the affine presentation of the
similitude scheme and its point comparison.
