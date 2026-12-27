# Changing representatives before the first average

`DescentInvariantStatement` gives a sufficient set of local comparison conditions for the replacement in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.2 (1), p. 873. The local constants are those of VII.5.7 and VII.5.9 (pp. 825–826, 831–833). The matching sums use the transport calculation of VII.7.8, p. 899.

The original transferred function is $y_0$ and the replacement is $y$, both in the same stable orbital quotient. The two transfers can have different source spaces. `DescentRows.Laws` records the change of normalization by $c$, covariance by $i^{-1}$ and orbital transport by $g^{-1}$. The regular rows of the original transfer must determine its target. The hypothesis `LocalProducts` gives the two families of matching tuples and local transfer laws, with products of the old and new constants $\delta_j$ and $\delta'_j$. The product of the changes of twisted factors is $g$, and that of the descended factors is $ci^{-1}$. Both comparisons use the same scalars as the matching sums.

Under these hypotheses and the two component statements `DescentGermStatement` and `DescentRowsStatement`, the change in the local product satisfies

$$\delta'_j(ci^{-1}g^{-1})=\delta_j,\qquad \delta_j y_0=\delta'_j y.$$

The resulting equality of sums gives the replacement used before the average over rational representatives and auxiliary elements. If the new constants all have a common value $\omega$, the resulting term is $|J|\omega y$, including when the index set is empty. In VII.7.2 this common value comes from VII.6.10. The statement assumes the matching and transformation laws and does not construct the representative change geometrically.
