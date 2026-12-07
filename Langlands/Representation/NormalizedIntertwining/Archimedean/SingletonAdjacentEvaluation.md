# Character covariance on the adjacent compact charts

The factorizations in `SingletonAdjacentCompactCharts` evaluate the induced
functions via the singleton Levi and upper unipotent covariance. Only the two
adjacent determinant characters contribute to the scalar. The difference of
the corresponding half exponents is \(1\), by `blockHalfExponent_eq_rank`.

Writing \(u=s_i-s_j+d_i-d_j\) with \(d_i,d_j\) the inducing character
exponents, the real scalar at \(z=\cot\theta\) is
\((\sin\theta)^{u+1}\) on \(0<\theta<\pi\). In the complex case normalized
absolute value is squared Euclidean norm, so the scalar is
\((1+|z|^2)^{-u-1}\). The diagonal entries used here are positive in both
cases, which removes the angular characters from these scalar factors.

When both adjacent diagonal entries are \(-1\), the real character multiplier is the sign determined by the sum of the two parities. The normalized absolute values of the diagonal entries are one.
