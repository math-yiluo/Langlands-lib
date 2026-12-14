# Sections of the finite Hermitian plane

Write $A$ for the finite adeles of $\mathbb Q$ and $D=A\otimes_{\mathbb Q} B$.
Let $B$ be a finite-dimensional simple rational algebra in which every nonzero
element is a unit. Fix a second-kind involution $\sigma$, extended to $D$,
and a basis of rational symmetric elements. Write $T$ for the associated
`traceLevelLinear` and $H$ for `traceLevelLift` over $A$.

For almost every $y$ under additive Haar measure on $D$, the map
$$
L_y(z)=T(\sigma(y)z+\sigma(z)y)
$$
has an $A$-linear section. `IsNormalizedFrameFamily.ae_plane_section` gives
a continuous linear section at the middle coordinate of almost every frame
in each normalized finite fiber for a unit coefficient $a$. The assertion
is pointwise in the frame and imposes no continuity on the choice of section
as $y$ varies.

To derive the two directions for `FiniteAdeles.ae_exists_section`, take a
central element moved by the involution. Its difference with its conjugate
is central, skew and nonzero, hence a unit. Extension of scalars gives a
central skew unit $t$ in $D$. Set $p(v)=H(v)/2$ and $q(v)=-t^{-1}p(v)$.
By `traceLevelLift_symmetric` and `traceLevelLinear_lift`, $p(v)$ is
symmetric and $T(2p(v))=v$. Centrality and skewness now give
$$
L_1p=L_tq=\mathrm{id},\qquad L_tp=L_1q=0.
$$
This proves the Haar assertion. Absolute continuity of the middle projection
from `HermitianMiddleProjection` transfers it to each fiber. Continuity of
each section follows from the module topology on the tuple space.
