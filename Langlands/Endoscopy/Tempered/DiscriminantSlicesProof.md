# Proof of the regular slice criterion in self-dual measures

`Langlands.Endoscopy.Tempered.discriminantSlices` applies `sectionSlices`
separately at each regular comparison point. The key is to select the
incident orbit before computing its mass.

First `homogeneousRay` propagates the fiber description under square
dilation. It gives the convergent invariant values, the coordinate changes
on the centralizers, their determinant law and uniform smallness. Restrict
the exponential chart using `AdjointSlices.exp_centralizer` so that the
stabilizer condition becomes commutation. Conjugation equivariance follows
by transporting the exponential under the algebra automorphism. The
restricted chart retains the same forward function.

At $x_r$ use the differential hypothesis in `transverseSection` and then
`raySection`. This yields an index $j$ and conjugators $g_n$ for which the
dilated conjugates of $X_j$ agree eventually with the section values and
tend to $x_r$. In particular this is an incident pair. `incidentFrame`
transports the centralizer coordinates from a neighborhood of $x_r$ to
$X_j$. Rank-nullity at $x_r$ and the two centralizer identifications give
$\dim(Y/\ker d_{X_j})=\dim\operatorname{im}d_{x_r}=2\sum_i k_i$.

The trace formulas from `RowDiscriminantMass.traceFacts` supply invariance,
skew adjointness and commutator covariance. `selfDualFrame` transports
mass one to the frame at $X_j$. Evaluating the homogeneity law on each
coordinate vector gives the required degree powers. Apply
`discriminantMass` to obtain the semisimple mass $a$ for $db$. Expand the
sum of the lattice and the commutator kernel using the frame at $x_r$.
With $c$ the given mass of the comparison orbit this gives
$a/c=\sqrt{|D_j|_F}$, so the assumed weight equals $\Delta_r(a/c)$.

Finally `frameMass` gives a compact open subgroup with the required
intersection masses along the sequence. The section and intersection
equalities hold together eventually, providing the local data for
`sectionSlices`.
