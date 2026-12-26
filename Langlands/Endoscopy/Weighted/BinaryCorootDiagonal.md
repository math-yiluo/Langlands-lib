# The diagonal of the geometric binary homomorphism

Fix a local Levi inclusion $M\hookrightarrow G$, write $K$ for the separable closure of $F$, and identify the pinned tori by the specified isomorphism $T_M\simeq T_G$. The map `ambientTorusToLevi` is $T_G\to T_M\to M$. Its composite into $G$ is the pinned inclusion. For a geometric ambient root $j$, `corootInLevi` takes the point of its coroot on $T_G$ over $K$ and uses this map to view it as an element of $M(K)$.

Let $i$ be the index corresponding to $j$ in the based datum. For $t\in F^\times$ and any rational character $\chi$ of $M$, `corootInLevi_eval` gives the value of $\chi$ on this point as the scalar extension of

$$
t^{\langle\operatorname{res}(\chi),\alpha_i^\vee\rangle}.
$$

The proof first identifies the extension of a rational section with the constant point and verifies that the comparison `overField` commutes with homomorphisms. For a torus mapping into $M$, the evaluation can therefore be computed by the geometric character of the torus. This uses `Lie.characterValue_baseChange`, the comparison of rational and affine character values, and the constant point formula for the multiplicative group. On $T_G$, restricting $\chi$ to $T_M$ and pulling back by the inverse torus isomorphism gives the ambient weight of `LeviHeight.restrict`, by compatibility of the two lattices. The pinned torus evaluation formula and `LeviCoordinates.pairing` now give the exponent above.

Finally, `binary_diagonal` proves `LocalLevi.CorootDiagonal` for the root lift's binary homomorphism transported by `overField` and conjugated by the image of any $m\in M(K)$. The required Levi point is the conjugate of `corootInLevi` by $m$. Its image is the diagonal by `RootLift.binary_diag`, and conjugation cancels in every character since the multiplicative group is commutative.
