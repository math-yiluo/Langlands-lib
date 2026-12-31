# Convexity of Lie lattice membership

Fix a generic Lie vector and a real depth. The points of the reduced
building at which the vector belongs to the lattice at this depth form
a convex set in every translated apartment. This is
`LieFiltrationData.isChartConvex_mem_lieFiltrationOnBuilding` for an
adjoint-compatible filtration and building data satisfying the apartment
axioms.

The argument derives the assertion from the root decomposition used for
the Moy–Prasad isomorphism. First work at nonnegative depth in the
distinguished apartment. A root lattice can only increase along a
displacement on which the root form is nonnegative, by the defining
inequalities for the affine roots. The double root has the same sign
on this displacement. Thus the whole block of a root and its possible
double at the starting point belongs to the filtration at the endpoint.
For each block separately one may choose which endpoint of a segment to
start from, so that the displacement to an intermediate point has this
sign.

In `mem_lieFiltration_lineMap`, choose a generic cocharacter and use the
same enumerations of negative and positive indivisible roots at both
endpoints. `MoyPrasadIsomorphism.exists_sum_eq_of_mem_lieFiltration`
decomposes the vector at each endpoint. Subtract the two sums and use
`eq_zero_of_sum_pairWeightSpace_eq_zero` to identify the corresponding
blocks. Each common block therefore belongs to the intermediate
filtration. The central term is independent of the apartment point, so
adding the terms proves the assertion.

In a translated chart, the endpoint preimages of the fixed vector are
equal by applying the inverse adjoint action. The test
`mem_lieFiltrationReal` reduces membership at real depth to nonnegative
depth tests on shifted vectors, to each of which the segment argument
applies.
