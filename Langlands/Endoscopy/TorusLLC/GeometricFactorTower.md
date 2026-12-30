# Change of section and transfer of matching characters

Let $q:W\to G=\operatorname{Gal}(K/F)$ and $s,t$ be normalized sections
in the [finite splitting construction](FiniteMatch.md). The character
`sectionChange` on the cocharacter lattice has values
$$
 b(\nu)=\prod_{g\in G}\varphi\big((g\nu)(r(t(g)s(g)^{-1}))\big).
$$
Additivity of the cocharacter argument follows from tensor evaluation.
Reconstructing a dual point from these coordinates, `factorDual_change`
gives $Z_t(w)=b Z_s(w)(p_W(w)\cdot b^{-1})$, where $p_W$ denotes the
geometric projection. Indeed the [section change formula](../../GroupTheory/SectionTransfer.md)
produces the first product, the original cochain, and the inverse product
at $q(w)^{-1}\nu$.

Now let $Q:W\to H=\operatorname{Gal}(L/F)$ and $p:H\to G$ satisfy
$q=pQ$, with both projections compatible with $p_W$. Suppose both fields
split $T$. For the coefficient maps $u:\ker q\to K^\times$ and
$v:\ker Q\to L^\times$, assume that after embedding both targets into
$\bar F^\times$, transfer from $\ker q$ to $\ker Q$ applied to the
second map gives the first.

Choose a section of $q$ and a section of $\ker q\to\ker p$. For the
resulting [composite section](../../GroupTheory/SectionTransferTower.md),
`geometricFactor_composite` gives equality of the two [geometric
cochains](GeometricFactor.md) for every character of $T(\bar F)$. In each
coordinate, the translated cocharacter depends only on $p(h)$ for
$h\in H$. Grouping the factors over $G$ therefore gives the transfer
product followed by cocharacter evaluation and the character. The assumed
transfer identity gives exactly the factors over $G$.

Finally `Matches.tower` shows that two rational characters matched to the
same cocycle in these two fields coincide for arbitrary outer sections,
assuming $T$ affine. Extend the first character to geometric points and
use the composite section identity. The section change formula supplies
the extra conjugating element for the chosen section of $Q$. Hence the
same extension restricts to the second character.
