# Polar decomposition in a real covering group

Let $D$ be a triangular lift for a real general linear group and assume that
the projection $p$ is a covering map. The definition `positiveLift` lifts a
positive definite matrix $X$ along the segment $(1-t)I+tX$, starting at the
group identity. Positivity keeps this segment invertible. Homotopy lifting
gives joint continuity, and uniqueness of lifts shows that the lift of $I$
is the identity.

If $X p(g)=p(g)Y$ for positive definite $X,Y$, the corresponding segments
satisfy the same relation. Their lifts multiplied on the right and left
respectively by $g$ start at $g$ and project to the same path. Thus
`positiveLift_intertwine` gives the lifted relation.

Write $P(g)=\sqrt{p(g)^T p(g)}$ for `stretch` and define `polarLift` by
$g\,\widetilde{P(g)}^{-1}$. This continuous factor projects to the orthogonal
factor of $p(g)$. It equals one on the chosen lifts of the positive
diagonals because the diagonal lift and the positive lift agree at the
identity and project to the same family over the logarithmic parameters.

For $a,b$ projecting to orthogonal matrices, equivariance of the ordinary
polar factor gives $P(g)p(b)=p(b)P(agb)$ by cancellation. Lifting this
intertwining relation proves
$\operatorname{polarLift}(agb)=a\operatorname{polarLift}(g)b$.
This construction transports the real polar decomposition to the cover for
use in spin coefficients.
