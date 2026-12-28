# Grading by nonzero restricted weights

`ArchimedeanClassical.RelativeGrading` uses the signed weight path to place the graded adjoint blocks and the folded lambda factors on walls. This construction is derived from the grouping formulas of `ArchimedeanPathRays`, `ArchimedeanRaySpectrum` and `ArchimedeanRegroup`. It is useful for proper Levi subgroups because their own absolute coroots restrict to zero on their split centre.

The input consists of directions for the signed support of the weight path agreeing with signs at the three compact labels, a positive integral degree for each weight and a nonzero real scale for each direction. `spectrum` groups the supplied wall blocks with these degrees on the initial positive side and uses the trace axes and duality construction of `RootSpectrum.graded`. `axes` gives the trace axis condition. `scales` gives the return scale condition when the blocks of the initial positive weights have self-dual scales.

## Lambda factors

`constants` first takes inverse lambda factors over signed folded labels whose chosen absolute representatives restrict to a given weight. It then multiplies over the weights on each ray. This definition uses the initial Levi and the weight directions alone. In particular there is no direction assigned to the zero restriction. A constant lambda factor of one gives constant one.

Assume the three Levi lattices are standard, the two signed permutations are relative between them, and `ClassicalWeight.Realizes` and `ClassicalFold.Realizes` hold with the same lattices and permutations. By `constants_eq` the first grouping is exactly that of `ClassicalFold.Realizes.projection`. `constants_products` applies the two successive finite product formulas to identify the products over the three sets of crossed walls with the prescribed inverse lambda products over the first, second and direct folded inversion sets.

## Return scalar

For `returnValue` also assume an archimedean classical parameter and agreement of the determinants at the specified Weil element with the wall block determinants on returning weights. `Path.Rays.graded_returnScalar` applied to the weight path gives the weight determinant product and the paired product of grouped inverse lambda factors. `Path.Projection.prod_pairs` converts the latter to the paired folded product. Together these give `Parameter.returnValue` for the original folded path.
