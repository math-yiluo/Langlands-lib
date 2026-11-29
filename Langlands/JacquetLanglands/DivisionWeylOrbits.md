# The division-side Weyl map and its fibers

A matching elliptic torus gives an orbit map on the division side using the
same parameter space as the ordinary split Weyl map. The quotient coordinate
is a left coset of the fixed division centralizer. The map conjugates the
image of the torus point by a representative of that coset.

For either group, projection of a fiber onto the torus coordinate is injective
because the centralizer of every parameter point is the fixed subgroup of the
coset space. The image of that projection consists of the parameters conjugate
to the specified group element. Regular conjugacy is characterized by the
characteristic polynomial on the split side (`matrixConj_of_squarefree_charpoly_eq`)
and the reduced polynomial on the division side (`reducedCharpoly_unit_conj` and
`exists_divisionConj_of_regular_coefficients_eq`). For corresponding elements, the two sets of parameters therefore
agree. The two fibers have equal cardinality, which is the order of the split
rational Weyl group. The same argument identifies membership in the two orbit
images under correspondence.

The construction implements the comparison of elliptic tori and rational Weyl
orders in Badulescu 2002, §6, pp. 745–746.
