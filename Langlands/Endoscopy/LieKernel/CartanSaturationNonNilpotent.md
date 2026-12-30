# Descent at points with nonnilpotent adjoint

`CartanSaturation.NonNilpotentStatement` isolates one step of an induction on the dimension of
a Lie algebra for `CartanSaturationStatement`. It assumes `ChartStatement` in the same universes.
Fix a nonarchimedean local field $F$ of characteristic zero and a finite-dimensional Lie algebra
$L$ over $F$ with nondegenerate Killing form. Assume the compact saturation bound `Bound` for
every smaller finite-dimensional Lie algebra over $F$ in the same universe with central radical,
for every abelian parameter subspace and all choices of additive Haar measures.

Then for any abelian subspace $T$ of $L$, any additive Haar measures on $L$ and $T$, and any
$z$ such that $\operatorname{ad} z$ is not nilpotent, some neighbourhood of $z$ satisfies `Bound`.
Thus the volume estimate is uniform over all regular parameter patches with positive constant
half-discriminant, including patches on different positive levels.

This internal step is motivated by descent to the centralizer of the semisimple part of $z$.
The condition on the adjoint ensures a dimension drop. The resulting local estimate is the input
away from the nilpotent cone in `NilpotentDescentStatement`.
