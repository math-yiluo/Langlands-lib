# The complex dual of a standard Levi

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, (1) and the following paragraph use a dual Levi
described as a centralizer and identify the corresponding rational Levi.
`Langlands.Endoscopy.MW.DualFaceStatement` compares these two descriptions
for a standard face, in the canonical split complex dual groups.

Let $f$ give the standard face of $M$ in $G$ determined by $\nu$.
The map $u$ denoted by `f.push` identifies the cocharacter lattice of the
Levi torus with that of the ambient torus. Take a character $x$ on the
ambient torus for which $\langle x,\alpha_i^\vee\rangle$ and
$\langle\alpha_i,\nu\rangle$ vanish for exactly the same indices.
`dualCocharacter` realizes $x$ as a morphism from the multiplicative
group to the canonical complex dual of $G$ through its pinned torus.

There is a closed embedding $j:\widehat M\to\widehat G$ representing the
full centralizer of this morphism. On maximal tori it induces an
isomorphism $e$ such that pullback by $e^{-1}$ on characters is $u$.
In particular, for $t$ a complex point of the dual Levi torus, $j$ sends
the section attached to $t$ to the one attached to $t\circ u^{-1}$.
This comparison specifies the torus map and leaves the choice of root
vectors open.
