# The averaged norm and the regular torus

Write $n=[\Gamma:N]$ and $D(y)=ny-\sum_{a\in\Gamma/N}a y$, using the chosen representatives of the quotient. This integral numerator of the difference in the comparison formula is `normDifference`. Its formation commutes with torus morphisms by equivariance (`normDifference_map`). If $n v=q_*D(y)$, then $n v$ is a sum of negatives of augmentation generators, so the class of $v$ lies in the torsion subgroup (`normDifference_torsion`).

For a regular basis $b_a$ the norm of each basis vector is the sum of all of them. By linearity the norm kills $D(b_1)$ (`normDifference_regular_norm`). The norm is invariant under translating the basis and therefore annihilates the augmentation submodule. If the class of $x$ in the ordinary coinvariants is torsion, some nonzero integer kills the norm of $x$. The lattice is torsion free, so the norm vanishes. The augmentation calculation in `RegularTorus` then gives that the class itself vanishes.

`regular_torus_subsingleton` applies the given equivalence of the torus family to the object $[T[1]\to T]$. Its quotient is the identity and its torsion coinvariants have just been shown to vanish, so its rigid cohomology has at most one element. This is used for differences of cocycles whose restrictions agree.
