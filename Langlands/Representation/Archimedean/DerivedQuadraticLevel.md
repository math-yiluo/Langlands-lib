# The derived quadratic level

Let $L$ be a finite-dimensional real Lie algebra with nondegenerate Killing
form on the quotient by its center, $S=[L,L]$, and $P$ the projection onto
$S$ along the center. For a bilinear form $B$, `derivedQuadraticLevel` is
$q(x)=B(Px,x)$. The projection is idempotent and has trace $\dim S$ by
cyclicity of trace applied to inclusion and projection.

Suppose $B$ is symmetric and invariant. The center pairs to zero with every
bracket. Thus $B(Px,y)=B(Px,Py)=B(Py,x)$, and $q(x)=B(Px,Px)$. Since
$P[z,x]=[z,Px]$, invariance gives $B(Px,[z,x])=0$, so the raising operator
for $q$ commutes with the distribution action of every adjoint field.

If the Killing form of $S$ is nondegenerate and $\operatorname{ad}x$ is
nilpotent, the derived adjoint of $Px$ is nilpotent. The nilpotent Euler
element lemma supplies $w\in S$ with $[w,Px]=Px$. By invariance $q(x)=0$.

If $B$ is nondegenerate and $S$ is nonzero, polarization shows that $q$
cannot vanish identically, since otherwise every element of $S$ pairs to
zero with all of $L$. The quadratic zero set lemma therefore gives
$q\ne 0$ almost everywhere for additive Haar measure.
