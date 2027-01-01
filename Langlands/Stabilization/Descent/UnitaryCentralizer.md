# The orthogonal centralizer and the rational fibre

At the rational identity of `UnitaryChart` use right conjugation. In the
original geometric coordinates the fixed equation for a matrix $X$ is
$XPX^t=P$. The ambient group already imposes determinant one.
`specialOrthogonal` uses this row convention. On these matrices the two
formulas for the Galois action coincide, since $P$ has rational entries.
Thus `overQ` is the entrywise condition for descent here. In the transported
coordinates the form is $S$ because $g\lambda P g^t=S$.

`UnitaryCentralizerStatement` asks for connectedness of the full scheme
centralizer, equality inside the ambient geometric points of the full,
stable and neutral images, and the two special orthogonal descriptions
above. It also asks for a noncommuting pair and for the rational image
and all three rational subgroup indices. For the conventions of
`StableCentralizer` and `StableIndex`, the rational component index
$\iota$, fixed component count $\widetilde\iota$ and pointed cohomology
kernel count $j$ are each one. These claims concern this example. In
particular equality on rational points alone would not compute the fixed
component count.

## Counting a rational class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.8.4, pp. 920–921, (4)–(6), change the base point to the
rational representative under consideration. Here that point is the
identity in the rational chart. With $I$ the stable centralizer and $Z$
the full one, the inclusion on geometric points is the actual map of $I$
into $G$. In `UnitaryRationalFibreStatement` its set $Y$ is specified by
`IsStableTransporter`. The condition `returns` means that
$y^{-1}\theta(y)$ belongs to the **rational** twisted conjugacy class of
the identity. It picks out exactly the double class of the base point in
$I(\bar{\mathbb Q})\backslash Y/G(\mathbb Q)$.

The sole named input `DescentComponentsStatement` counts the double
classes in (5) using the fixed points of the quotient $Z/I$ and the image
of rational points in it. In this example both groups have order one.
The statement identifies the fibre itself and counts the representatives
returning to the identity in any finite selection without repetitions
that covers the base class. It does not assert that the whole stable
class has only one rational class. Incorporating the chamber factor in
(3) requires the separate parameter calculation.
