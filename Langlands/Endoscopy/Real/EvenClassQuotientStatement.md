# The central quotient in class coordinates

Consider a `Packet.GoodFamily` $F$ from the occurrence presentation of
AGIKMS (arXiv:2410.13504v3), §1.5. Assume that the determinant of the
all-ones vector $z$ is zero in $\mathbf F_2$. Write $V$ for the vector
space over $\mathbf F_2$ with one coordinate per isomorphism class, $d$
for `classDet` and $m$ for `classParity`. The coordinate of $m$ at a
class is its multiplicity modulo two. Thus $m$ records the determinant
signs of minus the identity on the individual multiplicity spaces.

`EvenClassQuotientStatement` asserts that $m\in\ker d$ and that there are
surjective linear maps
$$
P: V\longrightarrow F.\mathrm{OEven}, \qquad
P_0:\ker d\longrightarrow F.\mathrm{SOEven}.
$$
After summing occurrence coordinates in each class, $P$ sends the result
to the original occurrence vector modulo `centralRelations`. The
determinant after $P$ is $d$. Inclusion via `evenMap` after $P_0$ agrees
with applying $P$ to the underlying vector. Both maps kill exactly the
vectors $0,m$ in their respective domains. A complex additive character
on either domain factors through the indicated map precisely when it has
value one on $m$. When every multiplicity is even the two listed kernel
vectors coincide. The assertion allows the determinant to vanish identically.

This is a consequence of the occurrence comparison in `Packet.collapse`
and `Packet.evenComparison`. Collapsing classes takes the span of $z$ to
the span of $m$, which describes the additional relation on passing to the
central quotient. The result gives the two character descent tests for
comparing component labels in Appendix E.1. Identification of a geometric
centralizer with the class-coordinate model is a separate question.
