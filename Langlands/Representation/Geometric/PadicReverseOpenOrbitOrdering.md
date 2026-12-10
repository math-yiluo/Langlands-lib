# The inverse-reversal orbit first in the p-adic support ordering

The inverse block permutation gives an open orbit of the reversed
standard parabolic on the left coset space of the original
parabolic. The block Iwahori factorization puts an open subgroup
inside the product of the original parabolic with its opposite.
The base-coset orbit under the opposite parabolic is therefore
open. Conjugation by the block reversal identifies the reversed
standard parabolic with that opposite, and right translation
carries its base-coset orbit to the required orbit.

`PadicReverseOpenOrbitOrderingStatement` gives an ordering by
minimal permutation representatives in which this orbit comes
first. Begin with a finite ordering for which the initial orbit
unions are open. Delete the designated open orbit from its old
position and insert it first, retaining the relative order of the
other orbits. Each new nonempty initial union is the union of
the designated orbit with an old initial union, so it remains
open. Its first term is exactly the inverse-reversal orbit.
