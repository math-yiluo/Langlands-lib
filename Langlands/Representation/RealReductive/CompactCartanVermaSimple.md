# Simplicity and nondegeneracy of the lowest Verma module

For an imaginary dominant parameter $\lambda$, `isSimpleLowestVerma` proves that the lowest Verma module generated at $\lambda+\rho$ is nonzero and has no proper nonzero Lie submodule. The predicate `IsSimpleLowestVerma` records these two conditions. The proof uses the positive root cone and the scalar action of the trace Casimir.

First take any nonzero stable subspace of a weight module with weights bounded below by the positive root cone. A nonzero vector has finite weight support. Unless it already has a single weight, applying a Cartan element minus one of its eigenvalues can shrink the support while keeping the result nonzero. From a weight vector one can proceed downwards until all negative root spaces annihilate the vector. Indeed, evaluating the imaginary parts on a defining element gives a strictly positive lower bound for the step size since the positive system is finite. The empty system requires no steps.

In the lowest Verma module the resulting vector has weight $\lambda+\rho+\beta$, where $\beta$ is a sum of positive roots. Compute the central action on this vector by the sorted weight basis for the opposite chamber. Its parameter is $\lambda+\beta$. The trace Casimir also acts by its value at $\lambda$ on the entire module. Equality forces the sum to be empty by `eq_nil_of_traceCasimir_eq_of_add_sum_positive`. The original generating line is therefore contained in the subspace, which must be the entire module.

Finally, `IsSimpleLowestVerma.injective_form` applies simplicity to the kernel of the map to the Hermitian dual. Invariance makes the kernel stable and normalization excludes the whole module. Thus the pairing is nondegenerate.
