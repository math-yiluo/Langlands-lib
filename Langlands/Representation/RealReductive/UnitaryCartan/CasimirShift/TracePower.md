# Invariant derivatives of matrix power sums

For factor \(i\), `tracePower i k` is \(P_{i,k}(M)=\operatorname{tr}(M_i^k)\). `traceDirection i V` is the complex linear form on the product algebra that takes \(X\) to \(\operatorname{tr}(VX_i)\). The real smoothness of \(P_{i,k}\) follows from the power map on the ambient normed algebra and continuity of the trace.

The derivative along \(MX\) inserts \(X_i\) into each of the \(k\) positions in \(M_i^k\). For a trace with a constant right factor \(V\), `leftInvariantDeriv_tracePower_mul` obtains the sum of \(\operatorname{tr}(M_i^{k-b} X_i M_i^b V)\) for \(0\le b<k\) from the Fréchet derivative of the noncommutative power map. With \(V=1\), cyclicity of trace makes each summand \(\operatorname{tr}(M_i^k X_i)\).

Differentiating a second time gives a complex bilinear map in the two directions before they are set equal. Its contraction by `sum_weighted_pair` reduces to the transposed matrix units in factor \(i\). For any two matrices \(P,Q\) in that factor the contraction of \(\operatorname{tr}(P E_{ab} Q E_{ba})\) sums to \(\operatorname{tr}(P)\operatorname{tr}(Q)\). Consequently
\[
\Omega P_{i,k}=k\sum_{b=0}^{k-1} P_{i,k-b}P_{i,b}.
\]
The \(b=0\) summand uses \(P_{i,0}=n\). The identity also holds for \(k=0\).

For the product of two trace directions, the contraction vanishes when the factors differ. In the same factor, \(\operatorname{tr}(V E_{ab})=V_{ba}\) gives \(\sum_{a,b} V_{ba}W_{ab}=\operatorname{tr}(VW)\). This proves `sum_traceDirection_mul`.

The signature adjoint conjugates trace and reverses products. On a group matrix it is the inverse, and on a real tangent direction it is the negative. These facts give `tracePower_inverse` and `conj_traceDirection`, the latter identifying the conjugate of \(\operatorname{tr}(M_i^k X_i)\) with \(-\operatorname{tr}(M_i^{-k}X_i)\).
