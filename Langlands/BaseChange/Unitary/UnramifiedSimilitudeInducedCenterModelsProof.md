# Rational Borel models for unramified unitary similitudes and their Levis

`unramifiedSimilitudeInducedCenterModels` proves [the four model assertions](UnramifiedSimilitudeInducedCenterModels.md). The construction works for a single multiplier field and for a product of unramified fields. The full group uses one block at each coefficient index. A standard Levi uses its specified consecutive blocks, reversed on the conjugate index.

## Integral groups and centres

For the underlying local-field setting see J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. **33**, part 1 (1979), §1.10, pp. 36–37, on hyperspecial points for unramified groups, and §3.8.1, p. 55, on integral points of smooth models with reductive reduction. The proof constructs the integral groups explicitly so that it can also identify the given level and triangular subgroups.

The multiplier idempotents partition the coefficient indices. Each fibre is one orbit under conjugation by the fixed-coefficient condition. [MultiplierFieldOrbit](MultiplierFieldOrbit.md) transports the ground, multiplier and coefficient fields to a common universe. This gives a copy of the ground field in the universe of the group, as required even when the fields and indices originally live in independent universes. Taking rings of integers yields the finite étale coefficient towers used in [IntegralBlockOrbit](IntegralBlockOrbit.md).

Over each multiplier ring take similitudes in the algebra of matrices supported on the prescribed blocks. Restrict scalars to the ground integer ring and take the product. The splitting cover in [IntegralBlockProduct](IntegralBlockProduct.md) gives the ambient group, upper triangular subgroup, diagonal torus and diagonal projection with their required geometric properties. [BlockRationalModel](BlockRationalModel.md) passes these to the generic and residue fibres and identifies the generic unipotent radical by the kernel of the projection.

The full scheme-theoretic centre is represented on each orbit by block scalars. This follows by checking the centre inclusion on the split factors and descending it, as in [WeilSimilitudeCenter](WeilSimilitudeCenter.md). With the number of blocks in place of the matrix size, [DiagonalInduced](DiagonalInduced.md) identifies the restricted diagonal parameters with a restriction of the multiplicative group along a finite étale algebra. `IntegralBlockProduct.induced_center` combines the centre representatives and inducedness over the generic field.

## Identification with the prescribed data

[MultiplierOrbitCoordinates](MultiplierOrbitCoordinates.md) evaluates the scalar and coefficient tensors. [OrbitPointAssembly](OrbitPointAssembly.md) uses compatibility with the adjoint to assemble the points injectively. Its image is exactly the matrices satisfying the block support condition. In `fullComparison` any two coordinates have the same label in `Fin 1`, so this gives the entire group. In `leviComparison` the image equals the standard Levi by the off-block entry criterion. The level, torus, Borel and radical of this Levi are the intersections with the corresponding ambient subgroups.

[OrbitLocalComparison](OrbitLocalComparison.md) identifies the given level by integral lifts of the entries and multiplier units, and proves continuity using the entries of the matrix and its inverse. Diagonal, upper triangular and upper unitriangular conditions recover the other three subgroups, with multiplier one in the last case. [IntegralBlockComparison](IntegralBlockComparison.md) supplies the homeomorphism by the open mapping theorem and applies the geometric construction and the centre result.

Finally the ground field has the singleton multiplier presentation, and the upper algebra has its given product presentation. Applying `Comparison.exists_model` to both comparisons for each presentation yields the four conjuncts.
