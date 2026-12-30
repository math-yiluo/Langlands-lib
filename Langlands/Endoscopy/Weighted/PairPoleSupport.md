# Rational classes supporting the two kinds of positions

This application of `PairPoleDecomposition` and `PairOffsetUnits` concerns
the one-dimensional case of Halleck-Dubé, Lemma 16.21, pp. 159–160.
Suppose pole coordinates are given over the inertia fixed field, the
toral coordinates are unramified, and the exceptional root value has
valuation one.

A fixed simple-pole representative belongs to the distinguished rational
class. Its integral displacement condition is precisely the test
`distinguished_iff_integral`. Every position from any other class thus
has a torus representative. The set `torusSupport` consists of all classes
having such a representative. For two classes in this set, compare
their displacements. The exceptional coroot factors cancel from
the product of the first displacement with the inverse of the second.
Commutativity in the torus identifies this product with the test in
`ratio_of_torus`, which places the ratio of the representatives in
`offsetIntertwiners`. The two classes are equal by
`offsetIntertwiners_nonempty`. Thus `torusSupport` is a subsingleton,
and at most one class other than the distinguished one occurs in the
base support.

By `RootSquare.isSquare_iff` and surjectivity of Galois restriction, the
square condition is equivalent to fixedness of the oriented exceptional
value over the inertia fixed field. Its sign has no effect. In this case
the exceptional coroot factor is always one, so the identity is a torus
representative for the distinguished class. The support is therefore
exactly the singleton consisting of this class. These results concern
support and do not compute the number of translation orbits.
