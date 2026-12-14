# Maximal spherical eigenvalues on irreducible summands

`KPHasMaximalFirstHecke F V p` requires a spherical Hecke character on the given subspace of the rank-two canonical quotient at the finite place $p$. Its first standard eigenvalue must be $(q_p+1)c$ for a complex number $c$ of modulus one. The character condition includes existence of a nonzero spherical vector in the subspace.

For an irreducible summand, `KPHasMaximalFirstHecke.trivial` deduces that all commutators at this place fix the whole summand. Apply `kpLineStabilizer_of_maximalHecke` to the smooth part of the local action, which is isometric for the inherited norm. The resulting invariant line provides a vector fixed by every local commutator. Passing between the matrix and group scheme descriptions respects commutators. Conjugation by an adelic element sends each such single-place commutator to another one, as seen coordinatewise. For each fixed commutator, the vectors in the summand whose entire orbit it fixes form a closed invariant subspace by intersection of operator kernels. This subspace contains the nonzero spherical vector, so it equals the summand.

`kpLocalCommutatorsTrivial_of_maximal` applies this result away from a finite set and adjoins all archimedean places to the exceptions. It assumes the indicated eigenvalue condition at the remaining places.
