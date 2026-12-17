# The compact centralizer of the split part and the grading bound

For a parabolic pair $P$, `compactZeroSpace` consists of the real compact
vectors of restricted weight zero. For minimal $P$,
`differential_zero_of_compactZeroSpace` proves that every such vector in
the derived algebra acts by zero on each compact type satisfying the grading
bound with both basis index types in universe zero.

Take the regular element of the split part. The real and imaginary parts
of an anti-fixed vector commuting with this element are self-adjoint and
commute with the entire split part. Minimality puts them in the split part.
Consequently every compact vector $X$ of restricted weight zero commutes
with both parts. This verifies `HasSmallKernel` at $p=0$ for $iX$.

The two-sided eigenvalue estimate now gives zero imaginary part for every
eigenvalue of the differential at $X$ in the derived algebra. Its real part
also vanishes since a matrix coefficient on the compact group is bounded
and the action on an eigenvector along the one-parameter subgroup is
exponential. To rule out a nonzero differential with this spectrum,
`differential_zero_of_spectrum` applies `quarter_turn` to positive multiples
of $X$. If a coefficient of the differential is normalized to one, its
value at $tX$ is $t$. Yet the quarter-turn formula bounds that value by
the supremum norm of the original group coefficient, independently of $t$.

These are internal consequences of the defining regularity and minimality
conditions, the grading estimate and the compact differential formulas.
