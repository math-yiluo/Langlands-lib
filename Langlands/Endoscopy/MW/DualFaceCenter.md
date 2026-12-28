# The full center of a dual cocharacter centralizer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2, p. 58, use the inclusion of dual centers for a standard
Levi to compare cocycles and to normalize a twisted endoscopic element.
`Langlands.Endoscopy.MW.DualFaceCenterStatement` describes the Levi center
in the ambient pinned torus for a Levi defined by a cocharacter.

Let $D$ be a based root datum, $x\in X$ a character, viewed as a cocharacter
of the complex dual torus, and $R$ a closed matrix embedding of the complex
dual group. Write $H$ for the centralizer of $R(x(\mathbb C^\times))$
inside the image of the dual group. A matrix belongs to $Z(H)$ if and
only if it is the matrix of a point $z\in\operatorname{Hom}(Y,\mathbb C^\times)$
of the canonical dual torus satisfying
$$
 z(\alpha^\vee)=1\quad\text{whenever}\quad
 \langle x,\alpha^\vee\rangle=0.
$$
For $x$ dominant the same criterion holds with only the **simple** coroots
of zero pairing. Both criteria test the full center, including its finite
components. The first uses the description of the center of a split
reductive group as the common kernel of its roots. The second uses that
each coroot, up to sign, is a sum of simple coroots with nonnegative
integer coefficients.
