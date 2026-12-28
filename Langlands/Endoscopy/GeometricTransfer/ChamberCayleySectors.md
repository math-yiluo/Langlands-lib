# Sector jumps from sums of Cayley comparisons

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123, use the
independence of the Taylor expansion of the normalized orbital integral
from the chamber under a local cuspidality condition. This module gives a
sufficient condition for the wall estimate `EllipticFamily.Jump` used to
prove this independence. It allows smooth changes of normalization and
finite sums of comparisons.

## Generators

Fix the family $B$, a test class $x$, and a direction $v$ on a simple wall.
`Cayley.Generated B x v` is the class of functions obtained by addition and
multiplication by functions smooth at zero from the following two kinds of
functions.

* A smooth germ which vanishes on open sets accumulating at $tv$ for every
  sufficiently small positive $t$.
* A difference $f-g$ of two smooth germs related by a
  `Cayley.Wall.Comparison`. This uses regular values of a Schwartz test on
  an ordinary connected real group. The group and comparison may vary
  among the summands.

`jump_of_cayley` assumes that for each pair of sectors meeting at a simple
wall there is a common simple direction in their closures for which the
difference of their extensions is generated in this sense for every test.
It concludes the jump estimate when the chamber coordinate space is finite
dimensional.

## Passing to derivatives

`Cayley.Jet B x v f` records smoothness at zero and the `Word` property for
all fixed directional derivatives of $f$ evaluated at $tv$. Each derivative
is thus controlled by derivatives in outside charts with coefficients
allowing polynomial poles. For the first generator, continuity of the
iterated derivative at $tv$ forces the derivative to vanish there. For the
second, `Comparison.words` supplies the difference of the derivatives.
At each finite order the functions are sufficiently differentiable near
zero to identify this difference with the derivative of the difference.

Addition respects the property by linearity. For multiplication, evaluation
of a Fréchet derivative on a fixed vector inserts that vector in the last
slot of the next iterated derivative. Hence the property passes to each
directional derivative. Induction on the order now applies the product
rule to $af$, reducing to products of $a$ with a derivative of $f$ and of
a derivative of $a$ with $f$. At order zero the multiplier is bounded along
the ray by continuity. All these arguments use eventual equalities for the
chosen finite order. This proves `Generated.jet`. The finite dimensional
estimate `jump_of_words` then gives the stated result.
