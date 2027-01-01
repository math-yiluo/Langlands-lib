# Rational conjugacy classes inside a stable class

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.6, p. 84, describe a surjection from double cosets onto the
rational classes inside a semisimple stable class and its injectivity in the
strongly regular case. `KStableClassesStatement` applies this description to
the disjoint unions of I.4.7, pp. 85–86, using the corrected (st1) relation
of `KStable`.

Fix a point $p$ in a real twisted K-space $K$. For each component $i$ write
$t_i$ for the geometric transport of $p$ to that component. The source
`DoubleClasses` is the quotient of $Y_i(p)$ by left multiplication by
$I_{t_i}$ and right multiplication by $G_i(\mathbb R)$. `StablePart` consists
of the real points in component $i$ stably conjugate to $p$. The target
`RationalClasses` is its quotient by rational twisted conjugacy, using the
two-sided space `K.space i`.

`ClassFormula` prescribes the image of the class of $y$ as the rational orbit
of $y^{-1} t_i y$. The statement asserts the existence and uniqueness of a
family of such maps. Their disjoint union preserves the component index and
is surjective. These assertions use (st1) directly and need no restriction
on $p$. For $p$ strongly regular in a real K-triplet, the disjoint union is
bijective. No injectivity is asserted for singular semisimple points.
