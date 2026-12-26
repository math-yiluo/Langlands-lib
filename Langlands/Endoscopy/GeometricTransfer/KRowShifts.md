# Character shifts on real matching rows

The regular inversion in Mœglin and Waldspurger, vol. 1, I.4.9 and I.4.13, involves ratios of transfer factors. This module gives a criterion for selecting rows from the real K-space matching family by varying their character dependence on the rational classes. It adapts the finite duality argument of `SimultaneousTransfer.RowSeparation` to the real frame and uses the subgroup in `KClassSubgroup`.

`KDiagram.OrbitRows` requires an injective common list of tagged representatives $a_i$ for the given rows. The norm locus of a base row must equal the geometric orbit of the prescribed strongly regular point, whose twist has finite geometric outer order. The coordinates $x_i$ from `KRowClasses` give a bijection to the finite class group $H$. Membership of $a_i$ in each row implies that each factor $\Delta_{ji}$ is nonzero.

`Shift` from $j$ to $k$ by a character $\chi$ of $H$ means that some single $c\in\mathbb C^\times$ satisfies

$$\Delta_{ki}=c\chi(x_i)\Delta_{ji}\quad\text{for all }i.$$

Consecutive shifts compose by multiplication. For a given pair of rows the character is unique, since one cancels the nonzero factors, evaluates at the identity to recover the scalar, and uses surjectivity of the coordinates. In the ratio of the entries at $i,r$ the common scalar cancels, leaving the multiplier $\chi(x_r/x_i)$.

`Allows` requires a shift to be possible from every row within the family. The available characters form a submonoid, hence a subgroup `shifts` by finiteness of the dual group. Under `Separates`, each nonidentity class is detected by some available character. The annihilator is therefore trivial. The order reversing bijection between subgroups of a finite abelian group and those of its complex dual proves `Separates.allows` for every character. Choosing a shift of the base row for each character gives `Separates.select`, an injection into the row indices by uniqueness. Separation is an explicit hypothesis on the given factors.
