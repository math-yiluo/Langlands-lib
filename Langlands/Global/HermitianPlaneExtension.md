# Orthogonal complements in a hyperbolic extension

`diagonalPair` uses the right module convention
$h_c(v,w)=\sum_i \sigma(v_i)c_iw_i$. `extendedFramePair` adds the plane
with pairing $\sigma(y)z'+\sigma(z)y'$. For one diagonal coordinate this
recovers `framePair` by `extendedFramePair_unique`.

The following construction realizes varying a single diagonal entry in a
fixed ambient space. Take a unit $a$ and $b$ with $b+\sigma(b)=a$. If $a$
is symmetric and $2$ is invertible in the base, `plane_trace_half` supplies
$b=a/2$. Then $(1,b)$ and $(1,-\sigma(b))$ in the plane are orthogonal and
have values $a,-a$. In `planeDecomposition`, the components $t,r$ along
these two vectors give the plane coordinates
$$y=t+r,\qquad z=bt-\sigma(b)r.$$
Solving for $t$ gives $a^{-1}(\sigma(b)y+z)$, which fixes the order of
multiplication even in a noncommutative algebra.

`extendedFramePair_decomposition` expands the pairing in these coordinates.
The coefficients indexed by `some i` remain $c_i$, the coefficient at `none`
is $a$, and the final summand contributes $-\sigma(r) a r'$. In particular
`extendedFramePair_orthogonal_iff` identifies the right orthogonal complement
of `planeLevelVector` with exactly the image of the enlarged diagonal space.
The computation uses only the trace equation and invertibility of $a$.
Symmetry of the $c_i$ is needed for the form to be Hermitian.
