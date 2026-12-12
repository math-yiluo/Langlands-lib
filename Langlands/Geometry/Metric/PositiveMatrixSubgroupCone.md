# The positive cone of a matrix subgroup

`PositiveMatrix.SubgroupCone S` is the subtype of positive definite matrices
whose units belong to $S$, with the metric inherited from `PositiveMatrix`.
When $S$ is closed, this subtype is complete because the map to matrix units
is continuous.

If $S$ is stable under transpose, its elements act on the cone by
$g\cdot A=gAg^T$. The action laws and isometry property come from ambient
congruence. If positive real powers also stay in $S$, the segment from $A$
to $B$ stays in the subtype: the square root of $A$ belongs to $S$, and
congruence by its inverse, a power, and congruence by the square root all
preserve the subtype. The midpoint then satisfies the ambient
semi-parallelogram inequality for every point of the subtype.
The ambient segment is the positive-power segment of Moakher,
*A Differential Geometric Approach to the Geometric Mean of Symmetric
Positive-Definite Matrices*, §2.3, printed pp. 738–739.
[Published paper](https://doi.org/10.1137/S0895479803436937)

`PositiveMatrix.SubgroupCone.range_unit_eq` identifies the subtype's image
in matrix units with the products $gg^T$ for $g\in S$. In one direction it
takes $g=A^{1/2}$ and in the other it applies congruence to the identity.
