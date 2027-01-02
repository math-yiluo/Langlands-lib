# Comparison of the ordinary and endoscopic differential systems

This is the induction and commutator argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.5, pp. 1017–1019. `DifferentialComparisonStatement` gives equality of the two families of operators at every element of the ambient centre under the hypotheses below.

## Two systems on the same torus

In the notation of `DifferentialSystem`, take `Op` to be the ring of matrices of regular differential operators on the common regular torus and `Fun` the space of columns of smooth equivariant functions. The members of a column are indexed by the matching Cartans of IX.2.3. Use ordinary weighted orbital integrals and the diagonal ordinary family $\delta$ in the first system. `companion` replaces the integrals by $J$, the endoscopic integrals, keeping the same tests, centre, operators and functions. The detection hypothesis for $J$ says that the action on the unweighted integrals determines an operator. Both families must satisfy their corresponding `SolvesEquations`.

`ComparisonInputs` specifies the common diagonal action $\partial_{z_T}$, and for each $M<G$ a chart and element $\Omega$ of the centre. Its radial action must be the chart Laplacian, and the two operators from $M$ to $G$ at this one element must agree. These are the uses of the normalized Casimir and the computations in IX.1.7 and IX.2.4. Both families must have decaying coefficients as in IX.1.3(ii). The comparison is conditional on these data and `LaplacianRigidityStatement`. It applies to abstract systems and does not identify a group's Casimir or construct its transfer.
