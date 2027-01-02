# Ratio and scalar coordinates on the split torus

`splitRatioChart` identifies the determinant-norm-one diagonal group with the product of the idèle group and the norm-one idèle group. Its forward map `splitRatioMap` multiplies the Jordan section at $t$ by the scalar $u$. The entries are $su$ and $stu$, where $s$ is `splitIdele` at $-\log|t|/2$. Thus `diagonalDegree_splitRatioMap` gives the first logarithmic degree as $-\log|t|/2$.

The inverse takes the ratio of second to first entry and the norm-one component of the first entry under `jordanLogChart`. For the inverse identities, division cancels the common scalar. In the other direction the determinant condition makes the two logarithms sum to zero, so that the degree removed by `jordanLogChart` agrees with the section's degree. The maps are continuous by the formulas and multiplicativity follows from diagonal multiplication.

`splitRatioPrincipal` identifies the rational subgroup in these coordinates with two copies of the principal idèles. Principal parameters $a,b$ give the diagonal $(b,ab)$, with inverse taking $(x,y)$ to $(y/x,x)$. These are internal coordinates for comparing quotient measures in the split and Jordan integrals.
