# Evaluation of the third-factor cocycle in the auxiliary L-group

`positionComparison` proves `PositionComparisonStatement`. This is the
comparison of the three embeddings in the proof of Kaletha, *Covers of
reductive groups and functoriality* (arXiv:2209.14357v2), Proposition 4.5.1,
pp. 66–68.

Apply `RelativeSectionsStatement`, with the hypotheses
`RelativeCharacterStatement` and `WeilEvaluationStatement`, to the original
sections $g,h$. Its second clause with both conjugators equal to $1$ gives
$k$ with $h_w=j(k(w))g_w$, and its third clause gives the unique character
$I$ valid for all the indicated conjugates. `TorusComparisonAt` gives the
parameter and character of the auxiliary pullback. Applied to $r$ and $k$, it produces an ordinary cocycle
$$
a=f^*k\cdot u_0/f^*r,
$$
together with the inverse central law and the comparison for its character.

To identify $a$ independently by the two twisted images, let $y$ lift $h_w$
with $\xi(y)=j_1(u_0(w)^{-1})h_0(w)$. The element
$j_A(r_G(w)/k(w))y$ lifts $g(r_G(w),w)$ by the multiplication law on the
Weil pullback. After applying $\xi$, the equation defining
`IsAuxiliaryRatio` follows from the commutative identity
$$
Y=\frac{KU}{X/Y}\,\frac{X}{K} U^{-1}
$$
with $X=f^*r_G(w)$, $Y=f^*r_H(w)$, $K=f^*k(w)$ and $U=u_0(w)$.
Injectivity of $i$ forces the same lift for any other proposed ratio.
Cancel its image on the right and use injectivity of $j_1$ to obtain
pointwise uniqueness. Finally $I$ has the parameter $k$ by taking both
conjugators equal to $1$, so the toral comparison applies to it.
