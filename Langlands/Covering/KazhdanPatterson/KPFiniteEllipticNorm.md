# Elliptic norm of a finite combination of covering characters

`kpFiniteEllipticNorm` proves `KPFiniteEllipticNormStatement` in the setting of `KPEllipticOrthogonalityStatement`. Let $\rho_i$ be a finite family of pairwise inequivalent irreducible square-integrable representations modulo the center of the Kazhdan–Patterson cover, genuine for the same faithful coefficient character, with the same unitary central character. Let $\Theta_i$ give their character values above the regular elliptic locus. For any complex coefficients $a_i$, put $\Theta=\sum_i a_i\Theta_i$.

On the preimage of each elliptic torus, take its Weyl integration weight times $|\Theta|^2$ on the good regular locus and zero elsewhere. These functions descend to integrable functions on the respective quotients by the covering center. Summing their integrals, each divided by its quotient volume, over representatives of the elliptic tori gives

$$
\sum_i |a_i|^2.
$$

## Derivation

`kpEllipticOrthogonality` supplies descended integrable products for every ordered pair of characters. Form their finite sum with coefficients $a_i\overline{a_j}$. Expanding the squared modulus gives the required formula on representatives, including zero on the complement of the good regular locus. The elliptic torus index set is finite by `finite_elliptic_torus_representatives`. Linearity of the integral and commutation of finite sums reduce the normalized integral to the sum of pairings. Pairwise inequivalence leaves exactly the diagonal terms.
