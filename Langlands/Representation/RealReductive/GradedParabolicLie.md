# The nonnegative subalgebra of an adjoint grading

For an element $T$ of a complex Lie algebra, `RealGrading.nonnegativeLie T` is the sum of eigenspaces of $\operatorname{ad} T$ for real nonnegative eigenvalues. `positivePart T` is the sum for strictly positive eigenvalues. These internal constructions isolate the subalgebra and ideal needed for a theta-stable parabolic. They make sense without assuming that the eigenspaces span the full algebra.

The derivation identity adds eigenvalues under brackets. Induction on sums therefore gives a subalgebra and its positive ideal. Splitting off eigenvalue zero gives the sum of the kernel and the positive part. Independence of eigenspaces makes that sum direct and also separates the positive part from the nonnegative part for $-T$. The adjoint action of $T$ kills the kernel and preserves the positive part. Every Lie automorphism fixing $T$ preserves each eigenspace and hence both sums.
