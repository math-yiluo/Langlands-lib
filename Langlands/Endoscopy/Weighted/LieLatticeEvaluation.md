# Evaluation on the two enlarged tori

Let $E/F$ be Galois and $K/E$ a field extension. For a character lattice
$M$ with a Galois action, `LieLatticePoints.evaluate` uses the formula
$$ (z,b) \longmapsto \left(x \longmapsto \operatorname{incl}_{E,K}(z)^{b(x)}\right),
\qquad z\in E^\times,\quad b\in\operatorname{Hom}(M,\mathbb Z). $$
This is additive in the two arguments with the multiplicative groups
written additively. The proof of equivariance uses commutation of field
inclusion with restriction of automorphisms and the inverse action on
characters in the dual action on $b$.

Apply the formula to the enlarged character lattice of `ConnectedCentreDatum`
with the two actions of `LieTorusTwist`. The evaluations of the respective
translates of the same cocharacter have equal projections to the common
quotient by `quotient_cochars`. On embedded cocharacters the twisted
evaluation equals actual evaluation over $E$ followed by extension of
points and the enlarged torus inclusion. Indeed, evaluating on a character
restricts it to the original torus and `chart_extend_tmul` then gives the
same power.

`LieMatchingChart` supplies the following identifications for a centralizer
torus $T$ split over $E$ and a Lie orbit factor with stabilizer $T(K)$.
The cocharacter lattice over $E$ is identified equivariantly with the
original cocharacters. A pinned torus homomorphism into the acting group
is equivariant and agrees with the centralizer identification on the
points trivial on the root lattice, whose images are central.

For algebraically closed $K$, `LieMatchingChart.tori` uses the geometric
centralizer chart and the auxiliary tori in `LieEnlargedPoints`. Given
local field data and a pinned action trivial on inertia,
`LieMatchingChart.inertiaData` uses the two evaluations above to construct
`LieInertiaData`. The pinned inertia action fixes all enlarged
cocharacters by `pinned_fixed`. Finally `LieMatchingChart.matching`
proves `LieMatchingInertia` by transporting `inertia_weyl` to the actual
cocharacters and applying `central_fixed` to the auxiliary centre.
