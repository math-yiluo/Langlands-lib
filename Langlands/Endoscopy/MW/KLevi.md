# Real parabolic classes and K-Levi spaces

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, I.3.5, pp. 63–65, define a real parabolic pair of a K-group
using a nonempty set of components. They require all components admitting
a real pair of the given geometric conjugacy class. They use the same
convention for twisted spaces.

`KSpace.Matches` uses the frame from component $j$ to $i$ followed by
conjugation by $g\in G_i(\overline{\mathbb R})$. It compares both the
parabolic subgroup and its Levi on every test over the algebraic closure.
`SamePairClass` quantifies over $g$. The correction on the twisted space
is $y\mapsto g\widetilde\phi_{ij}(y)\theta_i(g)^{-1}$ in left coordinates.
`pairSupport` tests for existence of an ordinary real pair of that class.

`KLeviSpace` presents a K-Levi space with its accompanying parabolic,
using `LeviSpace` with a rational origin on each retained component.
Coherence forces every retained index to belong to the support of the
same class, and exhaustiveness gives the reverse inclusion. This is a
presentation with choices of parabolics and coordinates.

`KLeviStatement` states that the class relation is reflexive, symmetric
and transitive and the corrected maps preserve the twisted parabolic
and Levi subspaces on all geometric tests. Every matching real pair
admits a rational origin as soon as one component does. Consequently a
single prescribed twisted Levi extends to a K-Levi space, and the support
can be read from any of its components. These consequences express the
component condition of I.3.5 using the parabolic descent criterion.
The assertion concerns the support and geometric maps. The construction
of the simply connected cocycles on the Levi is separate.
