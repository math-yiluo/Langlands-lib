# Round trips on generalized Cartan eigenspaces

`cartanPrimaryTranslation` models multiplication of a Cartan numerator by a
finite tensor character followed by central projection. Its inputs are a
family of shifts $L(\mu_i)$, coefficients $a_i$, an operator $p$ from a
commutative algebra, and an exponent $N$. It applies
$P_N(p)=1-(1-p^N)^N$ to $\sum_i a_i L(\mu_i)v$.

This polynomial comes from the uniform exponent in
`CartanGeneralizedEigenvectors`. For $N>0$ it preserves idempotents and it
commutes with ring homomorphisms. If all operators in the kernel of $\xi$
have $N$th power killing $v$, then $P_N(p)$ kills $v$ when $\xi(p)=0$
and fixes $v$ when $\xi(p)=1$. In the first case $1-p^N$ fixes $v$.
In the second case $1-p^N$ itself belongs to the kernel.

`cartanPrimaryTranslation_roundTrip` uses $N=|W|$. It assumes the shifts
carry primary vectors to the correspondingly shifted parameters and opposite
shifts cancel. It also assumes the orbit tests for the two operators on the
finite families of shifted parameters, regularity of the off-wall parameter,
`IsUniqueWallShift`, and cancellation of the two coefficients at each
selected weight.

The proof first treats a single primary component. For each successful
shift off the wall, the unique return index is the same index, so the pair
of shifts fixes the component and the coefficients multiply to one. The
number of successful shifts is the wall stabilizer order by
`card_offWallWeights` and `card_weylFiber_eq_stabilizer`. Finally split the
invariant eigenvector into primary components by
`exists_sum_joint_generalizedEigenvectors_of_invariant_eigen` and use
additivity. The result is multiplication by the stabilizer order on the
original vector. This is the algebraic part of the character calculation
in Knapp (1986), Chapter X, pp. 380–381, with the nilpotent terms handled
directly by the projector polynomial.
