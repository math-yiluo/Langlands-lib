# A direct mate for opposite induction

This is a categorical calculation motivated by the induction comparison of
AGIKMS, Appendix B, Theorem B.2.3(5). Write $R\dashv I$ and $Q\dashv L$
for two adjunctions. In the intended application $R,Q$ are standard and
opposite Jacquet restriction respectively. Let $D,E$ be endofunctors on
the ambient and Levi categories. On a full subcategory of the ambient
category suppose we have a natural comparison $J:E Q\simeq R D$.

`directMate` transposes a map $R X\to E Q L A$ followed by the image under
$E$ of the counit at $A$. For $X=D L A$ and the inverse of $J$ this yields
$$D L A\longrightarrow I E A.$$
`directMate_natural` proves naturality by the counit identity and naturality
of the adjunction bijection.

`directInductionIso` uses full subcategories preserved by $D,E$ and carried
to one another by $Q,L,I$ in the corresponding directions. Suppose $D$
induces an equivalence and $E$ induces a fully faithful functor. For each
ambient test object $W$ in the subcategory, composition of $D g$ with the
mate is bijective as a function of $g:W\to L A$. It is the composite of the
opposite adjunction bijection, the action of $E$ on morphisms, precomposition
by $J_W^{-1}$, and the standard adjunction bijection. Taking $D W\simeq I E A$
gives a right inverse. Fullness of $D$ on endomorphisms of $L A$ and the
injective part of the same calculation for $W=L A$ give the other inverse
identity. In particular the formula for the comparison map itself uses no
choice of an isomorphism from a square of a duality functor to the identity.
