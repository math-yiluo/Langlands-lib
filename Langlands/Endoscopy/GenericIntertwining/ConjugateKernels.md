# Conjugation on inertia-fixed monodromy kernels

This linear algebra supplies the Frobenius comparison in `DualConductors`
for the normalizing factors of AGIKMS v3, §1.7 and Theorem 1.8.1.

`ConjugatePairEquiv A B` is a conjugate-linear bijection intertwining both
the group actions and the two monodromy operators. For every normal subgroup
$I$, the map and its inverse preserve the conditions $Nx=0$ and $ix=x$
for every $i\in I$. The restricted map intertwines the kernel operators
for every group element. The argument includes zero-dimensional kernels.

For a conjugate-linear bijection $e$ and basis $b$ of the source, use the
coordinates $y\mapsto\overline{b^{-1}(e^{-1}y)}$ on the target, where
$b^{-1}$ denotes the coordinate map. This map is complex linear, and the
associated basis consists of the vectors $e(b_i)$. Applying these
coordinates to the intertwining equation gives entrywise conjugation of
the two matrices. `ConjugatePairEquiv.matrices` applies this construction
on the inertia-fixed kernels.

At the base field, `ReflectedPair.of_conjugateDual` assumes continuous Weil
actions, a conjugate-linear pair isomorphism from $A$ to its dual and a
linear pair isomorphism from the dual to the opposite pair $B$. Composition
and restriction give the geometric Frobenius matrices needed by
`ReflectedPair.of_dual`, hence the reflected Euler and epsilon tests. The
existence of the two isomorphisms is a separate representation-theoretic
condition.
