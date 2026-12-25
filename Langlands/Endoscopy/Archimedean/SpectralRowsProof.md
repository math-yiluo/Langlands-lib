# Extracting rows from joint eigenvalues

`Langlands.Endoscopy.Archimedean.PW.Levi.spectralRows` proves `SpectralRowsStatement`, the algebraic expansion in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 462–463 (`moeglin-waldspurger-2016-twisted-stabilization-1`).

Choose a representative $u$ of an ambient orbit. Every auxiliary orbit in its fibre has a representative of the form $j^{-1}(g u)$ for some ambient Weyl element $g$, where $j$ is the identification of parameter spaces. `ParameterMap.finite_fibre` bounds the fibre by the range of this map from the finite group.

At one Levi write $b_i$ for the chosen basis, $\xi_i$ for its local labels, and $c_i$ for the coordinate functionals. For each central operator $Z$, comparison on the basis shows

$$
 c_i\circ Z=\chi_{\xi_i}(Z)c_i.
$$

If $w$ has eigencharacter $\chi_\xi$, evaluate this identity on $w$. When $c_i(w)\ne 0$ cancellation gives equality of the two eigenvalues for every $Z$, so the separation property identifies the ambient types of $\xi_i$ and $\xi$. This is `Characters.type_of_coeff`.

In `Characters.eigenSpan_eq`, expand evaluation at $w$ by the finite basis expansion of $w$. Each term has the required ambient type by the coefficient argument. In the other direction, evaluation at a basis vector is one of the generating eigencharacter evaluations because the vector belongs to its designated block. `Characters.mem_eigenSpan_iff` rewrites membership in the resulting span as a finitely supported linear combination, using `Finsupp.mem_span_image_iff_linearCombination`.

For a Weyl operator use this equivalence on the whole product with the identity as the transform. For a transfer, choose an expansion for each stable coordinate on source tests. These coefficient functions, together with the orbit map and its finite fibres, give the specified rows.
