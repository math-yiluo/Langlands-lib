# The spectral product formula at zero

`realProduct` proves `RealProductStatement`. To take limits in Arthur's
splitting formula, exclude its exceptional hyperplanes, those of the face
expansion for the second family, and the walls of the restricted roots.
The resulting set is dense, so the filter at zero within it is nontrivial.
The root walls suffice for the chamber denominators of every face Levi.
The face expansion ensures that all the prime terms are evaluated on their
regular loci. Each prime sum ignores the projection onto its own face space.
Thus `exists_tendsto_cM` and `primeExtension` give limits of both sides on
the same filter. Uniqueness gives the first equality.

For the second equality, first split with the constant family $1$ in the
first slot. On a chamber the first coefficient is $1$ by `cQM_parabolic`.
On a smaller face it is the volume of the convex hull of zero heights by
`weightHull`. The relative space is nonzero, since otherwise the face space
would be all of $a$ and the face would be a chamber. The singleton has
measure zero in that space. The splitting therefore reduces to a sum over
chambers.

Apply this calculation in the smaller spectral space $b$. For a chamber
there, restriction from $a$ to $b$ carries the prime regular locus into
the corresponding regular locus for $b$. The subfaces and all the nested
restrictions agree. By `PrimeFace.induced_prime` the two prime sums agree
along that restriction, so their limits agree as well.
