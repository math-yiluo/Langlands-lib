# Convergence on signed nilpotent orbits

`SignedNilConvergenceStatement` concerns a finite extension $E/F$ of nonarchimedean normed fields with $F$ a local field of characteristic zero. An involution of $E$ over $F$ defines the signed adjoint and signed inverse transpose. The embeddings identify the group $H$ with the full fixed group and the space $T$ with all skew matrices. They intertwine the action with matrix conjugation.

For any two-sided Haar measure $\nu$ on $H$ and $v\in T$ with nilpotent matrix, the conclusion gives a distribution $D$ satisfying `QuotientOrbital ν v D`. In particular, a two-sided Haar measure on the stabilizer and a compatible measure on the left quotient exist. Every Schwartz–Bruhat test $f$ pulls back to an integrable function $[g]\mapsto f(g^{-1}\cdot v)$, and $D(f)$ equals its integral.

This is an internal specialization of `Tempered.RelativeConvergenceStatement`. The grading of a skew triple provides filtration duality and positive commutator lifts, and integral reduction for the signed form supplies compactness of the quotient by the filtration stabilizer. The stabilizer measure uses `SignedOrbitModulusStatement`. Transport through the two embeddings retains the given ambient measure.
