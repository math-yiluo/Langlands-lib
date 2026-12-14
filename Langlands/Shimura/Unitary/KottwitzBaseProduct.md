# The Kottwitz chart over the rational completion

`RelativeCM.baseEquivalence` identifies the local similitude points with the common multiplier subgroup of the relative chart. This is the base-field part of the product comparison for the unramified charts in Kottwitz §4, pp. 249–250 and Clozel §6.1, pp. 282–285.

The coefficient homomorphism in the chart is forced by the involution equation. As in `UnitaryChartDatum`, choose a scalar in one component of the place tensor decomposition and evaluate the equation on a diagonal entry. The involution of the decomposition uses completed CM conjugation. Since the rank is positive, the resulting identity determines the coefficient homomorphism everywhere.

`regroup` arranges the matrix product by the places of the real subfield. The standard antidiagonal adjoint in each fibre reverses both indices and applies completed CM conjugation, which gives compatibility with the chart involution. The tower of completion maps gives compatibility on scalar matrices. The diagonal map of the rational completion is continuous, so the topological product comparison applies with the module topology on the tensor product.

The matrix and multiplier projections have the original chart entries and the common scalar respectively. The integral condition for a completion agrees with its valuation-ring condition. Applying this to the matrix and its inverse identifies the levels. Reindexing the separability test for the characteristic polynomials gives `baseEquivalence_regular`.
