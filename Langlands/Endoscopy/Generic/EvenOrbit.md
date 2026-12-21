# Adjoint orbits in even orthogonal type

Use the rational Gram matrix $b$ of `EvenOrthogonal.gram` with parameter
$d\in F^\times$ and size $2m+2$. The subgroup `evenPoints` consists of the
matrices $g$ satisfying $g^\top b g=b$ and $\det g=1$ in those coordinates.
The action `evenAdjoint` on `EvenOrthogonal.lieSpace` is conjugation.

`EvenOrbitStatement` works over a nonarchimedean local field of characteristic
zero with a locally compact second countable group and its Borel measurable
structure. For every $X$, Haar measure on the stabilizer with its Borel
structure is right invariant when the stabilizer is locally compact. If
$X$ is nilpotent, `OrbitModulus` holds with exponent the rank of
$Y\mapsto XY-YX$ on the rational Lie algebra. For each $t\in F^\times$ it
gives a conjugation taking $X$ to $t^2X$, with ratio of stabilizer and group
Haar characters the additive scaling factor of $t$ raised to that rank.

This is a measure calculation for the orbital analysis used in AGIKMS D.1.2
and D.3. It uses the even orthogonal coordinates of Appendix A.3 for both
square and nonsquare $d$.
