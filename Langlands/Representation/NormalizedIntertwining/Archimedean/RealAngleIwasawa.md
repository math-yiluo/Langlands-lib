# Real rank-one Iwasawa factors

For \(x=\cot\theta\) and \(\sin\theta\ne0\), the rank-one matrix \(w n(x)\) is
\(\begin{pmatrix}0&1\\1&x\end{pmatrix}\). The factorization in
`angleWeyl_mul_transvection_eq_iwasawa` writes this as the product of
\(\operatorname{diag}(\sin\theta,(\sin\theta)^{-1})\), the upper transvection at \(x\),
and the rotation at \(\theta\) multiplied on the left by
\(\operatorname{diag}(-1,1)\). The diagonal is positive on \(0<\theta<\pi\).

The signed rotation lies in the orthogonal subgroup and is smooth on \(\mathbb R\)
as a map into the real general linear group. Coordinate insertion and real-place
insertion then give the smooth archimedean chart `realPlaceAngleCompact`.
