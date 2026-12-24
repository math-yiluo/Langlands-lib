# Full twisted centralizers along a geometric class

This gives a group scheme counterpart to the [transporter cocycle](RowCohomology.md)
for the rational classes in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.4.9, pp. 91–92. It follows from the
commutativity in a regular model and Galois descent of morphisms.

Let $F$ have characteristic zero. Let $p,q$ be rational points with
regular models for the same twist $\alpha$, and write $i_p:Z_p\to G$ and
$i_q:Z_q\to G$ for the inclusions of their full twisted centralizers.
Assume $q=x^{-1}p\alpha(x)$ over an algebraic closure. Then
`RegularModel.existsUnique_transport` gives a unique $F$-isomorphism
$e:Z_p\to Z_q$ satisfying `Transports`. This means that after base change,
for **every** such $x$,

$$
i_q\circ e=\operatorname{Int}(x^{-1})\circ i_p.
$$

Indeed conjugation intertwines the two twisted adjoint actions. Apply
uniqueness of the representing groups of their fixed subfunctors to
obtain the isomorphism over the algebraic closure. For a second choice
$y$, the element $xy^{-1}$ belongs to $i_p(Z_p)$. Inner conjugation by
this element is the identity on this entire subgroup scheme because
$Z_p$ is commutative. Thus the two maps agree, including on any other
components of $Z_p$.

Every Galois conjugate of $x$ is also a conjugator, so the restricted
map is Galois invariant. For the descent square, compose both sides with
the inclusion of $Z_q$. Naturality of the base change comparisons then
reduces the square to transport of an inner automorphism and the
independence just proved. The centralizer models are affine, so
`Descent.GaloisHom.iso` gives the required isomorphism over $F$.
Faithful flatness gives uniqueness. Functoriality of identity components
restricts the same square to the neutral tori in `Transports.neutral`.
