# Filtered monodromy in a right regular frame

Let $B=\mathbb C\otimes_K A$ with involution $\tau$ induced by $\sigma$.
For a complex similitude $g$ of multiplier $m$, `adjointPoint` is the
product of the scalar similitude of $m$ and $g^{-1}$. Its multiplier is
$m^2m^{-1}=m$. Its underlying element is $\tau(g)$ by $g\tau(g)=m$.

`AlgebraicRepresentation.isWeilNumber_of_rightFilteredMonodromy` applies
the filtered monodromy criterion to a right regular frame $c:B\simeq V$.
Suppose $g,h$ have multipliers $q,1$ respectively with $q>1$ an integer,
and their right multiplications in this frame are $T,H$. Assume
`HasFilteredMonodromy` for $T,H-1$ with the given kernel and toric data.
Assume also that $B$ is semisimple, that the coefficient representation
has rational scalar weight $w$ over the infinite field $K$, and that $h$
acts trivially on the complex coefficient space. Then every eigenvalue
of the coefficient action of $g$ is a Weil number of weight $w$ for $q$.

Indeed, conjugate left multiplication by $c\circ\tau$. The resulting
faithful algebra action evaluates at the adjoints of $g,h$ as $T,H$
since $\tau$ reverses multiplication. The adjoint of $h$ is its inverse
and still acts trivially. The theorem of `SimilitudeFilteredMonodromy`
therefore gives weight $w$ for the coefficient action of the adjoint of
$g$. On a $g$-eigenvector of eigenvalue $z$, this adjoint acts by
$q^w z^{-1}$ by extension of the scalar weight character. Invert this
Weil number and multiply by $q^w$, of weight $2w$, to recover $z$ with
weight $2w-w=w$.
