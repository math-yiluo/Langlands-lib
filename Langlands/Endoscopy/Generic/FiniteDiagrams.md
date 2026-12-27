# Finite torus diagrams for ordinary Lie transfer

Let $F$ be a nonarchimedean local field of characteristic zero and $K$ an
algebraic closure. Fix an ordinary context $C$ for connected reductive
$G,S,H$ over $F$. Each diagram for a Lie pair $(y,x)$ gives three embedded
maximal tori $X\subset G$, $Y\subset H$, $Z\subset S$ and identifications
$b\colon X\simeq Z$ from the inner twist and $a\colon Y\simeq Z$ from
admissibility.

A `DiagramConjugacy` from a diagram to a primed diagram consists of
isomorphisms $u\colon X\simeq X'$, $v\colon Y\simeq Y'$ and
$w\colon Z\simeq Z'$ over $F$. Each intertwines the corresponding torus
inclusions by conjugation by a rational point of the ambient group. The
isomorphisms satisfy $b'u=wb$ and $a'v=wa$.

`FiniteDiagramsStatement` gives a finite list of actual diagrams, each
with its own Lie pair, such that every diagram admits a `DiagramConjugacy`
to a list member. There is no requirement on the Lie elements under the
three isomorphisms or on the lifts in the simply connected cover. In
particular, a finite list can accommodate infinitely many Lie pairs.

This internal result allows a finite choice of embedded tori together
with the maps needed for the Lie algebra transfer and its comparison
with transfer near the identity in AGIKMS, Appendix D.3, pp. 183–185.
It does not compare transfer factors or their auxiliary choices.
