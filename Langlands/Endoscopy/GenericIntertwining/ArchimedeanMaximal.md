# Two archimedean grades in a maximal step

This module implements the arithmetic calculation of AGIKMS, arXiv:2410.13504v3, Lemma 2.2.2 (pp. 40–41) on archimedean Weil blocks. It uses the normalization with the inversion fields of §1.7 (pp. 24–25) and the restriction of scalars convention of Remark 2.6.1 (pp. 51–52).

`Maximal` has a tensor grade and a ground field second grade. For block lists $X,Y,Z$, the constructors `ofReal` and `ofComplex` form $X\otimes Y^\vee$ over the ground field and use $Z$ for the second grade. `ofUnitary` takes complex $X,Y$ and real $Z$. It induces the tensor to the reals, using the complex over real identities from `ArchimedeanProductStatement`. In each case $k,n_0$ are the dimensions of $X,Y$. The tensor rank lemmas in `ArchimedeanExchange` identify the exponent of the extension constant with $kn_0$. The list $Z$ for $R\circ\phi_\tau$ and the list of inversion fields must be supplied from the adjoint decomposition of the group in question.

`line` evaluates the ground field factors at $t+dz$ and $t+2dz$. The spectral data `maximal` evaluate the tensor over its own field. Write $w$ for the full product of rank-one Weyl factors and $u=\lambda^{kn_0}$. Substituting the induction identity of `TensorGrade.gamma_eq` gives the expression in `shahidi_eq`,
$$
 \frac{u}{w}\gamma_{X\otimes Y^\vee}(dz)\,\gamma_Z(2dz).
$$
`matches_step` compares the Arthur scalar by substituting the tensor $L$ identity at $t=0,1$ and the epsilon correction at $t=0$. It retains the full Weyl factor in the spectral step. Applying the two-grade limit of `ClassicalMaximal` now gives `product_limit`, the product of the two dual-to-direct $L$ ratios at one. The identity holds for the limit even if separate scalar evaluations have poles at zero. All scalar comparisons use the same additive character on the two sides of the comparison. Identifying the Shahidi expression with a local coefficient for a pinned operator requires additional input.
