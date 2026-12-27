# Cycle variation on the actual columns of a real matching row

The relative factor of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–3, compares related pairs, including pairs on different components of a real K-space. This module uses the cycle calculation of `KRealCycles` to give a sufficient condition for the character shifts of `KRowShifts`.

Let $H$ be the class subgroup for a strongly regular base point and let $i\mapsto x_i$ be the enumeration of $H$ from a row of a family `B` with common representatives. The reference index $o$ is the index with $x_o=1$. For a corrected transporter cocycle representing the actual point of column $i$, `coord_eq` identifies the image of $x_i$ in full centralizer cohomology with the class of the lift of this cocycle. This follows from uniqueness of the label of a point in the geometric orbit and the definition of the subgroup equivalence.

Write $F_{ji}$ for the row factor, a unit at each selected column. `Formula` identifies $F_{ji}/F_{jo}$ with the oriented relative factor. Both corrected term conventions give this identity under `Relative.Realizes` and an absolute normalization common to the row.

`CycleChange D j k` requires these formulas in a common convention for the two rows, equality of root ratios and a comparison of joint cycles at every column against the same dual variation $D$. The transporter in each comparison is required to represent that column. By `Relative.factor_change`, for the restricted character $\chi$ of $D$ we get
$$
 \frac{F_{ki}}{F_{ko}}=\chi(x_i)\frac{F_{ji}}{F_{jo}}.
$$
`CycleChange.shift` clears the denominators and uses $F_{ko}/F_{jo}$ as the common scalar. `separates_of_cycles` applies the sign test when every nonidentity class admits a variation with value $-1$ that can be realized from every row. Existence of these variations and the factor formulas are hypotheses.
