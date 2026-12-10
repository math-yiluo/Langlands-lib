# Recurrence for the trace volume of the compact unitary group

Let \(M_k\) denote the total Haar mass of \(U(k)\), normalized to exponential
density one for the absolute trace Gram density. The last-row map sends
normalized Haar to normalized sphere measure. Its local product formula
therefore gives two ways to compute the normalized mass of the same shrinking
product box at the identity of \(U(m+1)\).

Write \(v\) for the square root of the absolute trace Gram determinant of
the vertical basis and \(S_m\) for the sphere area. The product chart density
gives \(2^m v\). The measure of a product of the vertical exponential box
and horizontal last-row section gives \(v M_{m+1}/(M_m S_m)\). In Lean the
comparison multiplies both limits by \(M_m\), then cancels the positive \(v\)
and uses \(S_m=2\pi^{m+1}/m!\). Thus
\[
M_{m+1}=M_m\frac{(2\pi)^{m+1}}{m!}.
\]
