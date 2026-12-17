# Weighted coordinates on the split characteristic base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, (1.2.2) on p. 9 and the paragraph on homogeneous coordinates on p. 10, obtains affine coordinates by restricting the characteristic map to the Kostant slice. The grading of the principal centralizer specifies which coordinates have the same dilation weight.

For a split pinning `p` over a field `k`, let $V_j$ be the degree $j$ piece of the centralizer of the positive principal vector, as in `principalCentralizerGrade`. `KostantDegree p` ranges from zero to `coxeterBound p.base - 1`, with truncated subtraction. Degree zero is present even for a torus. `kostantRank p j` is the dimension of $V_j$. Smoothness supplies finite dimensionality of the ambient Lie algebra, so each $V_j$ has a finite basis. `kostantBasis` chooses these bases once over the field.

A tuple `v` over any commutative test algebra $A$ gives the Lie vector

$$x_- + \sum_{j,i} v_{ji} b_{ji},$$

where $b_{ji}$ is the chosen basis and the vectors are extended to $A$. `kostantVector_mem` proves slice membership by the defining span. `kostantVector_map` uses the composite scalar extension formula term by term. Composing with $\chi$ gives `kostantPoint`. The module proves its naturality from the naturality of Lie points, and `kostantPoint_section` recovers the displayed vector by a section satisfying `IsKostantSection`.

`KostantCoordinatesStatement` asserts that, under `GoodCharacteristic`, for every characteristic map and compatible toral dilation, `kostantPoint` is bijective on every such algebra and intertwines dilation by $t\in A^\times$ with multiplication by $t^{j+1}$ in degree $j$. The sum of the dimensions equals the rank of the character lattice. The weight shift accounts for ordinary scalar multiplication together with the principal grading that restores the coefficient of $x_-$. This formulation records the degrees by their multiplicities in the principal centralizer. It makes no separate identification with a classification of root system exponents.
