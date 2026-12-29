# Proof of the Levi and recovery assertions for the product datum

`Langlands.Endoscopy.MW.productLevi` proves `ProductLeviStatement`.
The proof uses the centralizer argument of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3 (1),
p. 60, and compares the result with the commutant in I.3.4, pp. 62–63.

## The intersections

Let \(A\) be the image of the given complex subtorus. It is connected and
contains the identity, so it lies in the identity component of the jointly
fixed Levi center. The centralizer criterion `joint_of_connected` applies
because \(A\) already cuts out the Levi dual in the ambient dual.

The product formula includes the smaller subgroup in the larger one. The
intersection of the endoscopic dual with the Levi dual is the centralizer
of \(A\) in the endoscopic dual. It is connected by
`DualTorusCentralizer.connected` in the given representation. Its elements
commute with the ambient parameter and also with the ratio of the two
parameters by Levi centrality. Consequently they commute with the smaller
parameter. Connectedness places the entire intersection in the smaller
dual. The other inclusion follows from subgroup containment. To obtain
the equality of L-subgroups, remove from any element of the intersection
the value of the section of the smaller subgroup at its Weil projection.
The quotient belongs to the dual intersection just computed.

## The connected centers and ellipticity

Write \(J\) for the identity component of the jointly fixed Levi center
and \(B\) for the connected fixed center of the smaller datum. Every
element of \(J\) commutes with the twist and the Levi dual, hence with the
smaller parameter. By connectedness it lies in the smaller dual. It
commutes with the whole smaller subgroup, so \(J\subseteq B\).

Ellipticity says exactly that \(B\) is central in the Levi dual. In this
case \(B\) commutes with the entire Levi L-subgroup by factoring its
elements into a dual element and a value of the smaller section. Since
\(B\) also commutes with the smaller parameter, it commutes with the
twist. This gives \(B\subseteq J\) by connectedness. Equality implies
ellipticity directly by centrality of \(J\).

## Recovery

The smaller dual centralizes \(B\). Conversely the centralizer of \(B\)
in the endoscopic dual lies in the centralizer of \(A\), since
\(A\subseteq J\subseteq B\). Thus the smaller subgroup has the
centralizer property defining a `DatumLevi`. It has the required section
and its dual is connected by the endoscopic datum axiom.

The reverse commutant contains this smaller subgroup. Removing a section
value from an element of the commutant leaves a dual element centralizing
\(B\), hence \(J\). The joint Levi criterion puts it in the Levi dual.
Therefore the reverse commutant is contained in the original Levi
L-subgroup. If the smaller datum is elliptic, \(B=J\) gives the opposite
inclusion. Conversely equality of the groups forces the entire Levi dual
to centralize \(B\), as required for ellipticity.
