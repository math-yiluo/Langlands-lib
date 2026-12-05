# Finite factors of a tensor realization

The compact group and Lie algebra act on the first factor of a complex tensor product. A second group acts on the second factor. If both factors are nonzero and the image of the injective equivariant realization is contained in a jointly irreducible subspace, the image is that subspace and the second factor is irreducible. The admissibility argument uses a nonzero, compact-finite first factor with continuous matrix coefficients and a target subspace of smooth vectors for the second group. For every open subgroup of the second group, the compact intertwiner spaces with values in the level-fixed part of the target subspace must be finite-dimensional.

## Tensor slices and irreducibility

`tensorSlice` composes insertion of a fixed vector in the first factor with the realization. For a nonzero first-factor vector, `tensorSlice_injective` chooses a linear functional taking value one on that vector. The tensor contraction of `PerfectTensorPairing` then recovers the second-factor vector.

`range_eq_and_irreducible_of_tensor` uses equivariance to show that the tensor image is stable under all three actions. Slicing at a nonzero vector of the first factor and taking a nonzero vector of the second factor gives a nonzero image in the jointly irreducible subspace, so the image equals that subspace. For any subrepresentation of the second factor, the tensor image formed with its inclusion is again stable. If that image vanishes, the slice makes the subrepresentation zero. If the image is the whole subspace, contraction of each sliced tensor through the inclusion puts every second-factor vector in the subrepresentation.

## Admissibility

`admissible_of_tensor` uses a slice at a nonzero first-factor vector to pull back open stabilizers from the smooth target subspace. To bound the dimension of fixed vectors at an open level, it takes the finite-dimensional compact orbit span of that first-factor vector. The basis matrix representation of this span is continuous by `GKModuleDensity.continuous_matrixRep`. Each fixed vector in the second factor gives a compact intertwiner from that matrix representation into the level-fixed subspace. Evaluating at the coordinates of the chosen first-factor vector recovers the injective slice, so the fixed-vector space injects into a finite-dimensional intertwiner space.

These deductions take the tensor realization and its equivariance as hypotheses. They use the stability and compact intertwiner predicates from `CuspidalArchimedeanPlaceComponent` and the continuous orbit-span matrix representation from `GKModuleDensity`.
