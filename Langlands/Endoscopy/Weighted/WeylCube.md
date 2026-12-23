# Removing a cube in the fixed logarithm test

The [adjacent kernel calculation](AdjacentKernel.md) gives fixed lifts
of cubes because the Cartan determinant is three. The following
reflection argument makes those lifts sufficient in the Weyl
comparison of the pairing in Mœglin–Waldspurger I.6.3(13).

Let $s^2=1$ and let $s$ act trivially on the coefficient group. For any
multiplicative two-cocycle $f$ put $P=f(s,s)f(1,1)$. For $g$ commuting
with $s$, applying the cocycle identity to the three placements of $g$
among two copies of $s$ gives
$$f(g,s)^2 P=f(s,g)^2 g(P).$$
Consequently $P^{-1}$ satisfies both [local lift](WeylReflectionLift.md)
conditions for $f^2$. Dividing a lift for $f^3$ by this lift gives a
lift for $f$ in `LocalLift.of_cube`. The factor at $(1,1)$ allows
unnormalized cocycles throughout.

Given a dual cycle $z$ with $z^3$ also a cycle, `cubeLog` cubes each
component of a logarithm of $z$. Both boundary formulas commute with
cubing, so its evaluated cup is the cube of the original cup. Thus
`LocalSupport.of_cube` uses the [local support test](WeylSupport.md) for
$z^3$ to get the required lift for $z$, assuming surjectivity of the
cochain exponential and a geometric cycle.

`LogSupport.cubeSupport` constructs this test when the dual cochain at
$s$ is one. Suppose a subcomplex stable under the centralizer has fixed
lifts of the cubes of the point and all the centralizer cochain values.
Assume its point periods annihilate the geometric cochain at $s$.
Use the fixed part of this subcomplex as the large support and the
trivial subcomplex as the small support. Stability of the fixed part
follows from commutation with $s$. All reflection differences on it
vanish, as required for the small support.
