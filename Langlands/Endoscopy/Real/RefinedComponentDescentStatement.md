# Descending one-dimensional refined labels

Let $p:D\twoheadrightarrow C$ be a surjection of groups and $q:C\to A$
a homomorphism. The map `componentKernelMap p q` is the restriction
$p_0:\ker(qp)\to\ker q$. For a character $\eta$ of $\ker q$,
`ComponentExtension.inflate` sends an extension $\rho$ of $\eta$ to the
extension $\rho\circ p$ of $\eta\circ p_0$. All characters here are
homomorphisms to $\mathbf C^\times$.

`RefinedComponentDescentStatement` asserts two facts.

* A character of $\ker(qp)$ is trivial on $\ker p$ if and only if it
  descends uniquely to $\ker q$ via $p_0$.
* For each $\eta$ inflation is a bijection of the entire extension fibres
  and commutes with twisting by every character of $A$.

The group-theoretic reason is that $p_0$ is onto with kernel $\ker p$.
An extension of $\eta\circ p_0$ already kills $\ker p$ on restriction,
so it too factors uniquely through the quotient. This argument even allows
empty fibres and nonabelian groups. The module states these assertions.

This derived comparison separates two uses of the superscript $+$ in
AGIKMS (arXiv:2410.13504v3), Appendix E.1, and Kaletha–Mezo
(arXiv:2605.06922v1), §5.2, (5.2.1)–(5.2.5). The intended $D$ is a refined
disconnected component group and $C$ is its quotient used for ordinary
labels. For the trivial rigid twist the prescribed central character is
trivial. Applying the comparison still requires a surjection, triviality
on its **whole** kernel, and reduction to one-dimensional labels. The
statement itself makes no identification of geometric component groups.
