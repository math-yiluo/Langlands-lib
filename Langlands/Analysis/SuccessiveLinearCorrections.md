# Successive linear corrections

For a sequence of linear error maps \(R_n\), the map
`successiveCorrectionResidual R n` sends \(x\) to \(x_n\), where
\(x_0=x\) and \(x_{n+1}=R_nx_n\).
`sum_successiveCorrections` proves
\(\sum_{i<n}(1-R_i)x_i=x-x_n\) by telescoping.

Suppose \(p_m\) are increasing seminorms, \(B\ge 1\), \(0\le a<1\), and
the maps satisfy
\[
p_m(R_nx)\le Bp_m(x),\qquad
p_m(R_nx)\le A_m a^n p_{m+1}(x)
\]
with nonnegative \(A_m\). The constants are uniform in any auxiliary
parameter of \(R_n\).
`exists_successiveCorrectionResidual_le` gives, for each \(m\) and
\(0<q\le 1\), a seminorm \(p_k\) and a constant \(C\ge 0\) such that
\(p_m(x_n)\le Cq^n p_k(x)\) for every \(n\), uniformly in that parameter.

An induction applies the second estimate to the final \(j\) factors
of \(x_{n+j}\), giving a multiple of \(a^{jn}p_{m+j}(x_n)\).
The first estimate bounds \(p_{m+j}(x_n)\) by \(B^np_{m+j}(x)\).
Taking \(j\) with \(Ba^j\le q\) gives the claimed rate after shifting the
index and bounding the finitely many smaller indices by the first
estimate. This argument supplies an analytical step for summing
corrections to an approximation of the identity.
