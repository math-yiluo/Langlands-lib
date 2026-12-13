# Reversion sign for a lift of an involution

Let $Q$ have nondegenerate polar form on a finite-dimensional vector space
over a field with $2$ invertible. Suppose $a$ is an even Clifford unit
whose conjugation on vectors is an involutive linear isometry $s$.
If the image of $s-1$ has dimension $2n$, `reverse_of_even_involution`
proves $\operatorname{rev}(a)=(-1)^n a$. No norm condition is needed.

The proof generalizes the plane computation in `CliffordPlaneInvolution`.
The image of $s-1$ is negated by $s$ and orthogonal to the fixed space.
The projections $(1\pm s)/2$ give a decomposition, so the polar form is
nondegenerate on the image. Choose an orthogonal basis there. The word of
reflections in these vectors fixes the fixed space and negates every basis
vector of the image. Its even Clifford lift therefore agrees with $a$ up to
a scalar by `exists_smul_of_even_clifford_conj_eq`.

On an orthogonal word of length $m$, reversion gives the sign
$(-1)^{\lfloor m/2\rfloor}$. At each induction step, moving the first vector
through a tail of length $k$ contributes $(-1)^k$ by
`cliffordReflectionWord_conj`, since the tail reflections fix that vector.
The scalar relating the two lifts is unchanged by reversion. This includes
the empty word and hence the case $n=0$.
