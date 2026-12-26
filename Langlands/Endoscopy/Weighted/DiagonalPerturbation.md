# Specializing families of sections on the diagonal pencil

For a tuple $x$ of pairs of functions on the two charts and columns $c_j$ of the same shape, `perturb` forms the affine combination

$$
x_i+\sum_j y_j c_{ji},\qquad y_j\in k.
$$

The linear map `firstMap` takes the first component and includes it in the chart coordinate ring over the splitting field $K$. `Models` means that the base and coefficients of a polynomial affine family represent the corresponding first components modulo the chart equations. This permits testing the section family by the polynomial specialization theorem.

If the first components of a second set of columns equal the original ones multiplied by the parameter $t$, then the doubled polynomial family represents the combined columns. This is `Models.double`, since $t$ is represented by the variable indexed by `none`. Moreover `Models.specialize` identifies the polynomial specialization at the images of $y_j$ in $K$ with the first component of the perturbation. The proof maps addition and sums through the quotient map and uses the tower of scalar maps on constants.

For tuples indexed by the invariant generators, compatibility with the deck action passes to affine combinations by linearity and interchange of the matrix and column sums. Suppose $x$ satisfies `OpenSections` and all columns are compatible sections of the corresponding degrees, with vanishing jets through order $N$ on the first marked fibre and zero values on the second. Section membership is closed under these combinations, and linearity of the jet map preserves the jets of $x$. Hence `OpenSections.of_jetPair` gives `OpenSections.perturb`, retaining the prescribed values and open conditions.
