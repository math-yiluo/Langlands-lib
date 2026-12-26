# Heights and cosets for the face of a transverse root

Fix a root $i$ outside the base Levi root set $S$, an invariant frame,
and a root face $P$ as in `RootFaceCharts`. Write $v$ for the projection
of the coroot vector to the fixed flat of $S$. The relative flat of $P$
has dimension one by `RootLeviLine`, since its zero roots are exactly
those of the smallest invariant Levi containing $S$ and $i$. It contains
$v$ by `PairedInterval.projectedCoroot_mem`, and $v$ is nonzero by
`InvariantCut.corootPoint_ne_zero`.

Suppose $g$ belongs to the radical of the positive refining chart and
has an opposite factorization with a simple coroot pole in the negative
refining chart. The first lifted negative height is zero. For the
second, remove the opposite radical on the left and the integral factor
on the right. `lift_of_corootPole` identifies the remaining negative
height with $-v$. By `RootFace.dichotomy` these are all the heights of
the face. The projected hull is the segment from zero to $-v$, of
length $\|v\|$. This proves `faceWeight_of_oppositePole`. At integral
points both heights vanish and the one-dimensional volume is zero.

Given a root homomorphism with `TransverseAction` at an integral Lie
point, take the upper unipotents with parameters $r/\varpi$ for a
section $r$ of reduction preserving zero. The displacement of the Lie
point is $r$ times a fixed lattice vector. The difference between two
distinct parameters has order $-1$, so the quotient of the corresponding
unipotents has the opposite factorization of `RootHom.oppositePole`.
The nonzero face weight just computed precludes integrality of that
quotient, proving distinctness of the cosets. The zero representative
is integral and each nonzero representative has the same factorization.

Finally, `rootFaceRepresentatives` supplies this construction at every
integral Levi translate. The unit orders of the Levi roots give integral
toral conjugation by `IntegralToralClasses`. The transverse pair and its
rational root value then give the two root directions for the indicated
charts and the descended root homomorphism by `TransverseRootConstruction`
and `IntegralRootDescent`.
