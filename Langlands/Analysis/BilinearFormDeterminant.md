# Determinant of a map preserving a symmetric form

Let \(B\) be a symmetric bilinear form on a finite-dimensional real vector space. The statement `AbsDetOfBilinFormInvarianceStatement` says that a linear map \(A\) preserving \(B\) and fixing \(\ker B\) pointwise has determinant of absolute value one.

Choose a vector space complement to \(\ker B\). The restriction of \(B\) to this complement is nondegenerate. In the corresponding decomposition the matrix of \(A\) is block upper triangular, with the identity on the kernel and a map \(D\) on the complement. The projected map \(D\) preserves the restricted form, since the kernel is orthogonal to the whole space. Taking determinants in the resulting matrix identity \(D^{\mathsf T} B D=B\) on the complement gives \((\det D)^2=1\). The determinant of \(A\) is \(\det D\).
