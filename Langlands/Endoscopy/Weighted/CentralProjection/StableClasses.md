# Rational classes in the two geometric orbits

In §5.7 of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
the first comparison is between the trivial-datum functions \(r\) on
the two Lie algebras. The sum on p. 139 uses rational conjugacy classes,
whereas the central decomposition of group elements is naturally
available on geometric points. This lemma makes that distinction
explicit for the orbit calculation.

`StableModel` fixes a geometric Levi \(L\) acting on a set \(X\), an
action of \(\Gamma\), and identifications of the fixed points of \(L\)
and \(X\) with a rational Levi \(M\) and a rational space \(A\).
The rational action must agree under the identifications. The set
`locus` consists of the rational points of the geometric orbit of the
fixed point \(x\). The representatives use `LieClassPoints`, indexed by
`StableOrbit.RationalClasses`. `StableClassesStatement` asserts that
these representatives cover the locus and are unique up to the action
of \(M\).

`Regular` records an ambient geometric action and the inclusion of the
stabilizer at \(x\) in the image of the geometric Levi, together with
the comparison on rational points. Under these hypotheses the rational
ambient stabilizer at every chosen representative lies in \(M\).

For a second model, a `Projection` gives an injective map from its
geometric space to \(X\), compatible with the two base points, the
group map, the action of \(\Gamma\) and the map \(f\) on rational
points. Assume that every element of \(L\) factors as an element acting
trivially on \(X\) times an image from the second geometric Levi. Then
\(f\) is injective and carries the second rational locus onto the first.
In the central application the geometric map adds a fixed central
component to the image of a Lie algebra differential. The conclusion
on loci allows several rational classes above one rational class.
