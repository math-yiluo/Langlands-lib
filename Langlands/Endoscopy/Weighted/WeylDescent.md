# Descent of the logarithmic pairing by reflection tests

`WeylCup.descent` compares two restrictions of the logarithmic pairing
in the Weyl twist problem for Mœglin–Waldspurger I.6.3(13). It uses a
single geometric cycle and a single dual cycle on a common group $H$.
The two homomorphisms from $\Gamma$ to $H$ differ by a twist in a
Coxeter group acting trivially on the coefficients. The reference
homomorphism induces the given action on the coefficients and transports
simple reflections according to the twisting action. Assume surjectivity
of both exponential maps and fix an additive invariant on second
cohomology of $\Gamma$ with values in the additive copy of
$\mathbf C^\times$.

Each simple reflection may use its own pair of changes by boundaries
and its own `DescentTest`.

* `ordinary` allows the [local norm and support tests](WeylSupport.md).
* `period` checks norms on the geometric side after a single period
  evaluation. `of_kernel` constructs this test by the
  [subgroup criterion](WeylPeriod.md).
* `cube` uses support for the cube of the dual cycle. `of_fixed`
  requires regularity of the cubed cochain and triviality at the
  reflection of the original dual cochain. It derives fixedness of the
  point and centralizer cochain values by the cycle equations, then uses
  fixed lifts of their cubes in a logarithm subcomplex whose point
  periods annihilate the geometric cochain at the reflection.

`ReflectionTest.localLift` gives a lift for the original cup. In the
last case the [cube argument](WeylCube.md) removes the exponent before
transporting through the two changes of representative. The
[reflection lift theorem](WeylReflectionLift.md) combines these lifts
into an equivariant splitting. The two restrictions then differ by a
coboundary, so their values under the chosen invariant are equal by the
[restriction calculation](WeylRestriction.md).
