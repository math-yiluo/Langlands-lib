# Retaining geometric support in the decomposition by germs

The finite orbit condition in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.2 is an additional condition on
the supported forms of `ArchFiberPartition`. This module shows that it
passes to each summand, without any assumption on the number of orbits
in the support locus.

The key point is `GermPartition.select_test`. The selector of a piece
is defined on the orbital quotient, but on each test $f$ it agrees
modulo the joint germ kernel with multiplication of $f$ by a cutoff.
Use the set $V$ of indices where the selected transform agrees with
the original transform. It belongs to the filter of the chosen piece.
The cutoff for $V$ gives a new test $g$ with topological support
contained in that of $f$. Near the chosen support the two tests agree,
so their difference has vanishing germ there. At any other piece the
selected transform vanishes eventually. On those indices the transform
of $g$ vanishes too, since its multiplier vanishes outside $V$ and the
original transform is zero on the intersection with $V$.

Thus a distribution on the joint support evaluates its component at
$f$ by evaluating the original distribution at $g$. In particular any
additional support condition passes to the component
(`component_supported`), including support on the same finite union of
orbits (`component_geometric`). In the other direction sums preserve
finite orbit support. `geomEquiv` restricts the sum equivalence of
`ArchFiberPartition` to these geometric distribution spaces, with
evaluation given by the finite sum.
