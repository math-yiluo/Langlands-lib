# Reduction to two normalized plane masses

`WeilSiegel.PlaneMassComparison` asks for equality of two adelic stabilizer
masses computed in diagonal charts. The real Haar factors have the same
small ball normalization in coordinates from a basis of the skew lattice
of a stable order. The finite Haar factors give equal mass to the two
weighted line levels for a set of levels cofinal under divisibility.
`frameOne` is the reference symmetric level $1$.

`PlaneMassComparison.covolume` derives `TraceCovolumeComparison` from this
condition for a twist. Apply `sliceMultiplier_covolume_factorizations` with
one Haar measure on the common multiplier quotient. For each kernel use
`IsFrameAdjoint.exists_normalizedPlaneMass` with the same skew basis.
`HasFrameLineNormalization.matched` gives the required agreement of finite
masses. Multiplying the equality of plane masses by the common real scale
and the same multiplier quotient volume gives the result even for extended
nonnegative masses.

`unitarySimilitudeInnerTwistCovolume_of_planeMass` applies this argument
to the two adjoints in `unitarySimilitudeInnerTwistCovolume_of_singleEntry`.
For Gram matrices $G_x$ and $G_y$ with one changed diagonal coefficient,
`IsMatrixAdjoint.exists_twist` gives the symmetric parameter represented by
$G_x^{-1}G_y$. The adjoint it defines agrees with the second involution by
`IsMatrixAdjoint.intertwines`. The plane coordinates use $x/2$ and $y/2$,
so the common ambient form is the unchanged diagonal part plus a hyperbolic
plane and the two vector levels are $-x$ and $-y$. Equality of the normalized
masses in this situation is a hypothesis of the reduction.
