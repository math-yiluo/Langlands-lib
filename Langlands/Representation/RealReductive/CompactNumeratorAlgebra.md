# Finite formal characters and a quadratic differential operator

This module gives the algebraic calculation for the compact Weyl character formula of Wallach, *Real Reductive Groups I* (1988), §2.5.4, p. 67. It adapts the product rule in `Langlands.LinearAlgebra.FreudenthalWeylCharacter` to a real pairing and complex coefficients. The group algebra is on the full real weight space. All products and sums are finite.

Write $Q=\prod_{\alpha\in s}(1-e^{-\alpha})$, $2r=\sum_{\alpha\in s}\alpha$ and $\chi=\sum_i e^{w_i}$. For a symmetric form $P$, `lap P r` multiplies each coefficient at $\nu$ by $P(\nu+r,\nu+r)-P(r,r)$ and `diff P α` by $P(\alpha,\nu)$. Suppose `lap P r` kills $Q$. For each root assume
$$
(1-e^{-\alpha})U_\alpha=(1+e^{-\alpha})\partial_\alpha\chi.
$$
The product rule for the quadratic operator gives a cross term $2\sum_i e^{w_i}\partial_{w_i} Q$. Induction over the factors of $Q$ identifies this with $Q\sum_\alpha(U_\alpha-\partial_\alpha\chi)$. The shift in the operator on $\chi$ supplies precisely the missing derivatives. Hence if the unshifted operator applied to $\chi$ plus $\sum U_\alpha$ is $c\chi$, the shifted operator takes $Q\chi$ to $cQ\chi$.

Multiplication by one denominator factor subtracts the coefficient one root higher. This preserves lattice support and leaves coefficients unchanged at or above any upper bound for a functional positive on the roots. A reflection negating one root and permuting the others changes $Q$ to $-e^\alpha Q$, giving the shifted sign rule for its product with any invariant character.
