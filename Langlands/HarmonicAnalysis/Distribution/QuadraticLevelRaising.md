# The projected quadratic level as a raising operator

`quadraticLevelRaising` acts on distributions on a real open set by
multiplication by $-q/4$, with $q(x)=B(Px,x)$. It preserves vanishing
on every set. When $B(Px,y)=B(Py,x)$, it commutes with the distribution
action of each linear field $X$ satisfying $B(Px,Xx)=0$ for all $x$.
Both this commutation and the Euler commutator follow from the first
product rule for the divergence test.

For $P^2=P$ and $B$ symmetric and nondegenerate, let $H$ be the distribution
action of the linear field $P$ plus half its trace, and write $R$ for the
raising operator. Then
$$
 [H,R]=2R,\qquad [R,\Box_B]=H.
$$
The second identity follows by transposing the Laplacian product formula
with the identity profile. Transposition reverses the order of the bracket.
If $\Box_B=F+C$, $[H,F]=-2F$ and $[H,C]=0$, the Jacobi identity applied to
$[H,[R,F+C]]$ then yields $[R,F]=H$. This last argument works on any complex
vector space.

For a locally integrable density defining a distribution $S$, the quadratic
cutoff lemma gives $R(\Box_B-z)S=0$ when the defect vanishes off the cone
and $q$ is nonzero almost everywhere.
