# Upper bound for a short step of full fixers

`Iwahori.fixerStepBound` proves `FixerStepBoundStatement` from `FacetIndexBounds`. At an interior position $v$ on the segment from $p$ to $q$, assume `NoCrossing` from $v$ to $q$ on the common grid. The index imposed by also fixing $q$ inside the intersection of the full fixers of $v$ and $p$ is at most the index imposed by the depth-zero lattice at $q$ inside that at $v$.

The proof applies `fixerStepBound_of_lattice` from `FacetSlopeDetection`, using `Chart.Coordinates.lattice_relIndex_of_noCrossing` from `FacetLatticeStep` for the lattice calculation. The group calculation records one rational depth-zero vector for each coset representative. Its increasing root coordinates distinguish the cosets by the triangular action on the geometric Lie quotients. This gives an upper bound without a connectedness assumption on the fixers.
