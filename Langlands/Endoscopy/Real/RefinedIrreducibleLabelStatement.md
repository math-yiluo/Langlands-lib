# Irreducible refined labels over a connected character

Let $p:D\twoheadrightarrow C$ be a surjection with abelian target and let
$q:C\to A$ be any homomorphism. Fix a character $\eta:\ker q\to\mathbf C^\times$.
For a complex representation $R$ of $D$, `ContainsKernelLabel p q η R`
requires a nonzero vector on which $\ker(qp)$ acts through $\eta\circ p$.
This is containment on restriction. It leaves the rest of the representation
space unrestricted.

For finite-dimensional $R$, `RefinedIrreducibleLabelStatement` identifies
irreducibility together with this containment with the existence of a unique
extension $\rho:C\to\mathbf C^\times$ of $\eta$ for which $R$ is equivalent
to the scalar representation $\rho\circ p$. For every such equivalence it
also asserts irreducibility, containment and

$$
\operatorname{tr}(R^\vee(r^{-1}))=\rho(p(r))\qquad (r\in D).
$$

The argument behind the statement begins with a vector fixed by $\ker p$.
Normality makes the space of such vectors invariant. Irreducibility then
forces descent to $C$, where finite-dimensional complex irreducibles have
dimension one. Surjectivity of $p$ detects equality of characters. A scalar
representation exhibits the required vector and gives the displayed trace
by duality. Neither finiteness nor commutativity is assumed of $D$.

This module states a derived comparison for the label fibre of Kaletha–Mezo
(arXiv:2605.06922v1), (5.2.4)–(5.2.5), and its dual evaluation in (6.1.1).
The abelian quotient is motivated by the even orthogonal calculation in
AGIKMS (arXiv:2410.13504v3), Appendix E.1, pp. 196–197. Applying this to
refined components requires identifying the quotient map and descending the
connected character for the trivial rigid twist. The statement avoids
assuming that an irreducible label upstairs is already a character.
