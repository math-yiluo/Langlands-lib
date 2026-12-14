# Weight bases for finite compact modules at a compact Cartan

For a connected real reductive group with compact Cartan, a finite-dimensional
representation of the maximal compact subgroup with a differential in the
sense of `IsKTypeDifferential` has a basis of Cartan weight vectors. This
supplies the compact coefficient weights in relative cohomology calculations.

`cartanRestriction` pulls the group action back to the compact Cartan subgroup.
First consider an invariant line with nonzero vector $x$. Choose a functional
$\ell$ taking $x$ to $1$. The action on $x$ along a Cartan one-parameter
subgroup is multiplication by its matrix coefficient against $\ell$.
Differentiating this identity against every linear functional gives the
weight equations, with weight obtained from $Y\mapsto\ell(d(Y)x)$ by the
inverse of `compactWeightEquiv`.

The restricted representation has finite orbits in the sense of finite
orbit spans, and its orbit coefficients are continuous. By compact
semisimplicity its irreducible subrepresentations span. The compact Cartan
subgroup is commutative, so these subrepresentations are lines. The preceding
argument gives `IsKTypeDifferential.iSup_cartan_weightSpace`, the spanning
property of the differential weight spaces. Finally
`IsKTypeDifferential.exists_cartan_weightBasis` selects a linearly independent
spanning subset of their union, which is finite by finite dimensionality.
