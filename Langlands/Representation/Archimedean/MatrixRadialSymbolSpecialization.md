# Specialization of the matrix radial symbol

Let \(R\) be a commutative algebra over a characteristic-zero field \(k\)
and \(V\) an \(R\)-module with compatible \(k\)-action. Take Cartan
coordinates \(a_i\in R\) with unit differences for distinct indices,
derivations \(D_i\) satisfying \(D_i a_j=\delta_{ij}a_j\), and commuting
\(k\)-linear operators \(P_i\) on \(V\) satisfying
\(P_i(xv)=D_i(x)v+xP_i(v)\). Let \(b_{ii}=0\) and
\(b_{ij}(a_i-a_j)=a_i\) for distinct indices.

`MatrixRadialSymbolSpecializationStatement` identifies the sum of the
recursion \(w_{0,i}=f\),
\(w_{r+1,i}=P_i w_{r,i}-\sum_j b_{ij}w_{r,j}\) with \(q_r(P)f\), where
`matrixRadialPolynomialSymbol` defines \(q_r\).

The proof uses `matrixRadialPolynomialSymbol_identity`. It evaluates the
Cartan monomial of each term as multiplication after evaluating the spectral
coefficient in the commuting \(P_i\). The Leibniz rule for \(P_i\) matches the
formal Euler rule with spectral shift. Writing \(d=\prod_{i\ne j}(a_i-a_j)\),
induction identifies the evaluated numerator with \(d^r w_{r,i}\).
The term from differentiating \(d^r\) cancels the denominator derivative
in the numerator recursion. Summing and canceling the unit \(d^r\) gives
`matrixRadialSymbolSpecialization`.
