# Comparing half sums by adjoint multiplicities

`VoganLieResolution.adMultiplicity x r` is the complex dimension of the eigenspace for the real eigenvalue $r$ of the adjoint action of $x$. In a real grading basis the vectors indexed by the fiber over $r$ form a basis of this eigenspace. `IsRealAdBasis.sum_multiplicity` groups the terms of twice the positive half-sum by these fibers.

Suppose the multiplicity for $x$ at every positive degree is at most twice that for $y$, with a possible excess of one at a single degree $p\ge 0$. `IsRealAdBasis.half_sub_le` shows that the positive half-sum for $x$ minus twice the positive half-sum for $y$ is at most $p/2$. The proof sums the degree-wise comparison over the union of the two spectra and the singleton containing $p$. This internal estimate is intended for the full Lie algebra and its compact subalgebra.
