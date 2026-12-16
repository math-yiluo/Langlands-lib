# Comparing compact averages of Levi coefficients

For functions $\Phi,\Psi$ on a group and a subgroup $U$, `KPSameCompactMeans U Φ Ψ` means that the two sums
$$
\sum_j c_j\Phi(t_j),\qquad \sum_j c_j\Psi(t_j)
$$
agree whenever each is invariant under simultaneous left translation of the arguments by $U$. The index set is finite. The definition itself requires no topology.

`KPSameCompactMeans.of_corner_eq` proves this comparison for two admissible representations with one-dimensional spaces of vectors fixed by the compact open subgroup $K$. The two corner characters must agree. Each function is a coefficient $L(\rho(g)x)$ with $x$ fixed and $L(x)=1$. The functional need not be invariant.

The proof compresses a translate of $x$ by compact averaging. By `integratedAction_doubleCosetIndicator_eq_smul_averageMap` and the description of the corner action on a fixed line, the compressed translate is the fixed vector times the double coset scalar divided by the number of right cosets. For a weighted sum that is constant under translation, `Jacquet.map_averageMap_of_forall_eq` permits insertion of this compact average. The answer depends only on the corner character. The auxiliary results `kpCompactMean_doubleCoset` and `kpCompactMean_invariant` give the unnormalized right coset sum and its left translation invariance.

`KPSameCompactMeans.sum_prod` applies this principle to a finite family of block coefficients. Suppose each block admits two choices with the same compact means. Assume that for every choice of one coefficient per block, the weighted product sum is invariant under simultaneous translation of the arguments in any one block by its subgroup. Then the sum for the first family agrees with that for the second. Induction on the set of replaced blocks absorbs all unchanged factors into the weights when replacing a single coefficient. This is the finite averaging argument needed to use the auxiliary series from `KPLeviSeries` in a Levi product.
