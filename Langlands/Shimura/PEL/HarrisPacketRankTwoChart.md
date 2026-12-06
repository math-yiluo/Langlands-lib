# The trace-zero directions in the rank-two Harris chart

The rank-two chart at the distinguished real place uses the signature matrix
\(\operatorname{diag}(1,-1)\). The matrices
\[
h=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
e=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
f=\begin{pmatrix}0&0\\1&0\end{pmatrix}
\]
give `cartan`, `raising`, and `lowering` by inverse transport through
the Harris complex Lie algebra chart. The matrix commutators prove
`triple`. With a single real place, subtracting the trace-zero
combination with coefficients \((X_{00}-X_{11})/2\), \(X_{01}\), and
\(X_{10}\) leaves a scalar matrix and the multiplier coordinate.
These coordinates give the central term in `exists_traceZero_add_central`.

The combinations \(ih\), \(e+f\), and \(i(e-f)\) are skew for the
signature adjoint. The corresponding real directions lie in the
kernel of the infinitesimal multiplier. The exponential of the
diagonal \(ih\) direction commutes with the Harris homomorphism, and every
point of the Harris centralizer fixes \(h\) by conjugation. The matrix
\(e+f\) defines `swapPoint`, an involution with multiplier \(-1\).
It permutes the entries of the diagonal Harris homomorphism by
complex conjugation, which gives `swap_conjugate_mem`, and it sends
\(h\) to \(-h\). `pointMatrices_swap_conj_diagonal` gives the exchange
of the entries of an arbitrary diagonal point in these charts.

The real direction `nilpotentDirection` has matrix \(ih+e+f\).
Its square is zero, so its exponential at time \(t\) has matrix
\(I+t(ih+e+f)\). The upper off-diagonal entry is \(t\), as recorded
by `exp_nilpotentDirection_entry`. These identities are calculations in the
Harris charts used to prove the rank-two packet decomposition.
