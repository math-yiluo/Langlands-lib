# Cayley coordinates on the upper unipotent subgroup

The strict upper skew space `upperSkewTensor` consists of tensors \(x\) whose geometric matrices are strictly upper triangular and whose involution is \(-x\). The filtration by superdiagonals adds degrees under multiplication. In particular \(x^n=0\) for any strict upper tensor in matrix size \(n\), so \(\sum_{j=0}^{n-1}x^j\) inverts \(1-x\).

For \(n>0\), `upperUnipotentCayley` identifies this space with the upper unipotent subgroup. The construction applies the centralizer Cayley chart at the identity with multiplier root one. Its defining relation is \(g(1-x)=1+x\), with \(g\) denoting the tensor part of the unipotent point. The geometric series expresses \(g\) polynomially, and \(g-1\) belongs to the strict upper space.

Conversely, for an upper unipotent point with tensor part \(g\), the strict upper tensor \(y=(1-g)/2\) gives \(\frac12\sum_{j=0}^{n-1}y^j\) as the inverse of \(1+g\). Multiplying it by \(g-1\) gives a strict upper tensor \(x\). The unitary identity turns the involution of \((1+g)x=g-1\) into \(\rho(x)(1+g)=1-g\). Cancellation then gives \(\rho(x)=-x\). The defining relation and the two invertible denominators prove that the polynomial maps are inverse.
