# Finiteness in a semisimple stable class

For a semisimple real point of a twisted K-space, `KClassFiniteStatement`
asserts finiteness of two sets. The first consists of the rational conjugacy
classes in its stable class. The second is the set of double cosets of
corrected conjugators. Both sets retain the index of the target component.

This is a finiteness consequence of the description in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.6–7, pp. 84–86, together with finiteness of local Galois cohomology and
of the component group of the geometric stabilizer. The corrected relation
and the two quotients are those of `KStable` and `KStableClasses`.
The full stabilizer can be larger than the subgroup used on the left of
the double quotient, so the assertion does not require injectivity of the
class map.
