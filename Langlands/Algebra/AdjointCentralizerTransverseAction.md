# The transverse action for a semisimple adjoint centralizer

`adjointCentralizer s` is the Lie subalgebra \(\ker(\operatorname{ad}s)\). For \(x\) in this centralizer, \(\operatorname{ad}x\) commutes with \(\operatorname{ad}s\) and preserves its range. `adjointCentralizerTransverseAction` is the linear map sending \(x\) to this restriction.

In a finite-dimensional Lie algebra, the kernel and range of a semisimple \(\operatorname{ad}s\) are complementary. An invariant complement to the kernel contains the range, and rank-nullity supplies the dimension equality. Consequently the restriction of \(\operatorname{ad}s\) to the range is invertible. If \(\operatorname{ad}s\ne0\), the centralizer has strictly smaller dimension than the ambient algebra.

For the Jordan decomposition \(x=s+n\) in `ReductiveAdjointJordanDecomposition`, the Lie algebra is finite-dimensional over a perfect field and the Killing form on its quotient by the center is nondegenerate. Both summands lie in the centralizer of \(s\). The restriction of \(\operatorname{ad}n\) is nilpotent and commutes with the invertible restriction of \(\operatorname{ad}s\). Their sum is invertible by the finite geometric series. This proves the transverse determinant condition at \(x\) used in Wallach, *Real Reductive Groups I*, §8.3.12.
