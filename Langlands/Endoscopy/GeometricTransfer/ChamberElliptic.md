# A homogeneous term on one elliptic piece

In Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123, the real
cuspidal germ argument uses the common expansion across elliptic
chambers after multiplication by the factor $\Delta_\eta$. The finite
Weyl group acts on the expansion by a character. `Chamber.EllipticPiece`
records the regular data for deriving this symmetry in each degree.

One reference chamber supplies a real vector space and smooth extensions
for the orbital rows. Each direction $z$ of each chart $d$ has a vector
$u_{d,z}$ in the reference space and a complex weight $a_{d,z}$ giving
the normalization relative to the reference chamber. A zero weight
excludes that direction from the piece. For every group element $g$
and reference direction $v$, `translate` requires a direction of nonzero
weight with vector $gv$ and regular evaluations equal to $a_{d,z}\chi(g)$
times the reference evaluations along $v$ for small positive radii.

`Common x` expresses the agreement of normalized Taylor expansions on
this piece. If $p_n$ is the reference homogeneous term of degree $n$,
the coefficient in each included direction is $a_{d,z}p_n(u_{d,z})$.
The regular identity passes to the coefficients by `Ray.read_multiple`.
Canceling the nonzero weight proves $p_n(gv)=\chi(g)p_n(v)$ on the open
set of reference directions. Both sides are real analytic on the entire
vector space by [ArchChamber](ArchChamber.md), so `transforms` obtains
the identity everywhere.

`PolynomialLifts C` is an explicit hypothesis of geometric realization.
For each equivariant diagonal polynomial $p$ from a continuous real
$n$-linear map it asks for a test in $C$ whose evaluations along all
the chart rays agree for small positive $t$ with
$t^n a_{d,z} p(u_{d,z})$. The other directions therefore have zero
contribution. This is the piece of the construction related to the
cuspidal image description in I.4.13, pp. 101–102. Its geometric
validity and the agreement across chambers are separate inputs.

`realize_degree` applies this hypothesis to the normalized $n$th
derivative. `Ray.read_power` computes the entire sequence of coefficients
from the positive germ of a monomial, including the case $n=0$.
Consequently the chosen test realizes exactly this degree and contributes
zero in every other degree. This is a degree-by-degree version of the
matching step for which the book uses an averaged smooth extension.
