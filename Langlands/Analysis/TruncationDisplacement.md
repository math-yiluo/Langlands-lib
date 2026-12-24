# Displacement of a truncated vector

Let $v\in S$ and $w=x-v\in S^\perp$ in a complex inner product space.
For a family $T(t)$, `HasNegligibleBoundary` means that for each $\epsilon>0$
and all sufficiently small $t$ there is a vector $u$ orthogonal to $S$ and to
$T(t)S$ with $\|w-u\|\le\epsilon |t|$. This condition is motivated by cutting
a tail off in a strip of width proportional to $|t|$. It only asks for a
norm approximation.

Take finitely many families $U_i$ satisfying this hypothesis. Assume they
start at $v$ when applied at time zero, preserve its norm, and have subadditive
displacement $m_i(t)=\|U_i(t)v-v\|$. For instance these three properties
hold for one-parameter unitary groups. Set
\[
 f(t)=\sum_i\operatorname{Re}\langle x,U_i(t)v\rangle.
\]
Suppose $f$ is differentiable and $f'$ is differentiable at zero, with
$f''(0)>-A^2$ for some $A>0$. `HasNegligibleBoundary.displacement` proves
$m_i(t)\le 3 A |t|$ for every direction and time. This estimate only needs
the stated scalar differentiability, even when truncation presents an
obstacle to differentiating a vector-valued orbit.

For the proof, the inner product of $w$ with $U_i(t)v-v$ equals that of
$w-u$ with the same vector. Its absolute value is at most
$\epsilon |t|m_i(t)$. Expanding the squared norm and absorbing this error
by completing a square gives
\[
 m_i(t)^2\le 4\operatorname{Re}\langle x,v-U_i(t)v\rangle+4\epsilon^2 t^2.
\]
Sum over the $n$ directions, taking $\epsilon=A/(n+1)$. The nonnegativity
of the sum of squares makes $f(t)-n\epsilon^2t^2$ locally maximal at zero,
so $f'(0)=0$. The second derivative test makes $f(t)+A^2t^2/2$ locally
minimal there. Substitution gives the desired bound near zero because
$n\epsilon^2\le A^2$. Subdividing the time parameter and using subadditivity
extends it to the whole real line. This argument derives a displacement
estimate for projections from the scalar second derivative method used for
smooth eigenrows.
