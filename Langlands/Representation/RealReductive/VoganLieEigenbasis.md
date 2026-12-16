# Computing the grading constraint in an arbitrary eigenbasis

`IsRealAdBasis` records a basis $b$ with $[x,b_a]=d_a b_a$ for real $d_a$.
For a finite-dimensional complex Lie algebra with central radical,
`real_shift_zero_of_basis` gives the following consequence of the imaginary
parameter constraint. Suppose $x$ is in the derived algebra, the covariance
algebra contains $x$ and the strictly negative eigenspaces, and $\chi$
vanishes on these eigenspaces. Suppose also the representation has a central
character with a parameter satisfying `ImaginaryOnDerived` on a split Cartan.
Then nonzero cohomology forces
$$\operatorname{Re}\chi(x)+\frac12\sum_a\max(d_a,0)=0.$$

The proof uses the diagonal coordinates to show that the kernel of
$\operatorname{ad} x$ is unchanged on squaring. The Cartan existence lemma
through such an element gives a Cartan containing $x$, which is split by
`splitCartanOfReductive`. Every adjoint eigenvalue is real since every
eigenvector belongs to the span of basis vectors of that eigenvalue.

To compare with this Cartan's weight basis, assign the diagonal entries
$f(d_a)$ to an endomorphism in the original basis. The same span property
shows it acts by $f(r)$ on the entire eigenspace of $r$. Taking the trace in
each basis proves `IsRealAdBasis.sum_eq`. The positive part function gives
`RealGrading.half_sum`, identifying the value of the positive half-sum in
`real_shift_zero` with the sum displayed above. This provides an internal
way to use that theorem with a basis adapted to a decomposition of the Lie
algebra.
