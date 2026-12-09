# The kernel of a hyperplane transition quotient on a stalk

`ProjectiveHyperplaneAnalyticTransitionStalkStatement` says that a germ killed by the cokernel projection of an iterated hyperplane transition is a multiple of the hyperplane equation in the chosen frame of the twisting line.

The stalk of a right tensor product is the tensor product of its stalks. A frame for its right factor gives a natural isomorphism with the stalk of its left factor. Iterating this isomorphism and using preservation of cokernels by the twisting equivalence transports the germ to the kernel of the original quotient map. There, `exists_smul_of_stalkMap_hyperplaneCokernel_π_eq_zero` supplies the required divisibility. The inverse stalk isomorphism transports the multiple back by linearity.
