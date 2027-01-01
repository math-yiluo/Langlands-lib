# Descent of root elements

`root_map` rescales a linked root parametrization to have derivative equal
to the chart vector $E_a$. Its derivative before rescaling is nonzero by
injectivity on tangent vectors, and the relevant weight space has dimension
one. Write $u(s)$ for the inverse of its value at $s$ in the chart. The
formula `KostantRootMaps.root_displacement` transported by `toLie` gives

$$\operatorname{Ad}(u(s))H=H+sX(a)E_a,$$

where $H$ has toral coordinate $X$. For a positive root, `root_unipotent`
uses torus equivariance to put $u(s)$ in the corresponding dynamic
unipotent subgroup.

`root_fixed` deals with the possible ambiguity of recovering a group point
from this action. For a regular lift and a tame parameter the displayed
vector is fixed over the tame field. Hence $u(s)^{-1}\sigma(u(s))$ belongs
to the centralizer of $H$, which lies in the chart torus by `RegularLift.torus`.
Thus $u(s)b u(s)^{-1}$ is fixed for every tame point $b$ of that torus.
The coroot shift in `separating_point` gives such a $b$ with root value $z$
of valuation two. In particular $1-z$ is a nonzero tame scalar. By
`Cameral.Wall.conj_torus` the conjugate is $u((1-z)s)b$. Division by
$1-z$ now gives fixedness of $u(s)$ itself for every tame $s$.
