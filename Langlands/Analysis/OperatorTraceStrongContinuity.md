# Trace pairing and strong operator convergence

`StronglyTendsTo A l A₀` means that \(A_n x\) tends to \(A_0 x\) along the
filter \(l\) for each vector \(x\) of the domain.

`operatorTrace_comp_tendsto_of_strong` shows that pairing with a fixed
trace-class operator \(B\) preserves strong operator convergence along an
eventually operator-norm-bounded family.

The proof uses `traceClassFactorization` to write \(B=XY\) with both factors
Hilbert–Schmidt. The trace of \(CB\) is the sum of the diagonal of \((YC)X\)
in a Hilbert basis, by `hilbertSchmidtProductTrace` and `operatorTraceBasis`.
For each basis vector \(e_i\) the diagonal entry is
\(\langle Y^*e_i,CXe_i\rangle\). Strong convergence gives its limit, and a
bound \(M\) on the operator norms gives the summable majorant
\(M(\|Y^*e_i\|^2+\|Xe_i\|^2)\). The Hilbert–Schmidt basis theorem and
adjoint property give summability. Mathlib's
`tendsto_tsum_of_dominated_convergence` then gives convergence of the traces.
