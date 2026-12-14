# Local Haar scaling in the first finite coordinate

`finiteDiagonalTuple` is the trace tuple $D(x)$ of the finite Hermitian
value of $(x,0,0)$. Write $L_y$ for `finitePlaneLinear σ c y`.
For a compact open additive subgroup $U$, a compact subset $K$ of $U$
and a set $T$, suppose there is a fixed $x_0$ such that
$$D(x)-D(x_0)\in L_y(U)\qquad(x\in T,\ y\in K).$$

`IsFrameKernelLimit.scale_planeRectangle` assumes a simple finite-dimensional
rational algebra, invertibility of all nonzero rational levels, the kernel
limit and summability for compact open tests. Fix a compactly supported
real-place Schwartz test and a finite-place additive Haar measure $μ$ on
one coordinate. The integral against the kernel limit measure with finite
factor $1_{S\times K\times U}$ equals $μ(S)C$ for a single complex constant
$C$ and every compact open $S\subseteq T$.

This follows from the rectangle factorization and kernel formula of
`HermitianPlaneRectangle`. For each $x,y$ choose $z\in U$ realizing the
displayed difference. `traceLevelLift_of_symmetric` recovers the equality
of the Hermitian values at $(x,0,0)$ and $(x_0,y,z)$ from the tuple equality.
Thus the first phase at $x$ is the first phase at $x_0$ times the plane
character at $(y,z)$. Integration of the character in the last coordinate
absorbs this factor by translation invariance on $U$. Fubini gives a
constant after the plane integration, with no measurability requirement
on the choice of $z$. The zero frequency scales by the product integral
formula and Haar uniqueness. Factoring $μ(S)$ out of the series gives the
claim.
