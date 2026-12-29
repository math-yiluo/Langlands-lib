# Coordinates for the full real orthogonal group

Let $M$ be a rotation model with complex chart $E$ for its marked real chart $e$. Write $j$ for the isomorphism `M.groupIso` onto the special orthogonal group and $c$ for `E.mirrorComponent`. On the semidirect product defined by `M.mirrorAction E`, the homomorphism `mirrorAssemble` is

$$
(g,a)\longmapsto j(g)c(a),\qquad a\in\mathbb Z^\times.
$$

The conjugation formula `mirrorAction_apply` supplies the compatibility needed by `SemidirectProduct.lift`. The determinant of the image is the real number $a$. Thus equality of two images forces their signs to agree, and cancellation followed by injectivity of $j$ gives equality of the first coordinates. Conversely the determinant of every real orthogonal element $x$ is a sign $a$, so $xc(a)^{-1}$ belongs to the special group and has a preimage under $j$. This gives `mirrorEquiv` for the abstract groups.

The restriction to $G$ is $j$ followed by inclusion. On the other component, `mirrorEquiv_realizes` identifies the image of $(t,-1)$ for $t$ in the compact Cartan with the twisted element realized by the ordered circle coordinates of $t$. Indeed `realizes_iff_realMirror` says that the element at coordinates $u$ is exactly $e(u)c(-1)$, by multiplication from the identity coordinates and uniqueness of real restriction.

For a bicontinuous rotation model, `mirrorHomeomorph` gives a topological group isomorphism in the product topology on the semidirect product and the real matrix topology on the full group. Continuity forward follows by multiplication. In the inverse direction the component is continuous because it is read off from the matrix determinant via the embedding of the two signs in the real line. Then $x\mapsto xc(a)^{-1}$ is continuous into the special subgroup, and the inverse of $j$ is continuous by hypothesis and the identification with the norm-one slice.
