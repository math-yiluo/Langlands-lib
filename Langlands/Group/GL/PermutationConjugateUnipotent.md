# Permutation conjugation, unipotent roots and root products

`permutation_inv_conj_entry` expresses entry \(i,j\) of \(w^{-1}gw\) as entry
\(w(i),w(j)\) of \(g\), where \(w\) stands for its permutation matrix.
Consequently, if \(u\) is upper unipotent and \(w^{-1}uw\) is upper triangular,
then \(w^{-1}uw\) is upper unipotent. `permutation_inv_conj_powerRoot_mem` applies
`upperUnipotentPowerRoot_mul_eq_mul` to the equation \(uw=w(w^{-1}uw)\).
It follows that the same conjugation of the polynomial construction
`upperUnipotentPowerRoot e u` is upper unipotent. Together with
`upperUnipotentPowerRoot_pow` for \(e\) nonzero in the field, this shows that these
roots stay inside \(U\cap wBw^{-1}\), with \(B\) the upper triangular subgroup.

`Geometric.prod_lt_mul_prod_lt_comp_eq_sq` specializes
`modulus_balance_root_products` to the usual order on the indices and the order
transported by \(w^{-1}\). The product of \(a_i/a_j\) over \(i<j\), multiplied by
the same product for \(a\circ w\), is the square of the product over
\(i<j\) with \(w^{-1}(i)<w^{-1}(j)\). The proof reindexes the permuted product
and removes equal-index terms, whose quotients are \(1\). This is the root
product calculation used to cancel the moduli in the Borel orbit computation.
